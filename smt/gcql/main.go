// gcql_motor: google/cql (Go) motorunu cql_arac.mjs "degerlendir" ile aynı istek/yanıt biçiminde çalıştırır.
//
// İstek (stdin, JSON): {"dir", "kutuphane", "ifadeler": [...], "vakalar": [{"id", "kaynaklar": {ad: metin},
// "simdi": ms}], "degerkumeleri": {url: [[sistem, kod], ...]}}. "degerkumeleri" isteğe bağlıdır.
// Yanıt (stdout): "@@SONUC@@" + [{"id", "degerler": {ad: {t, v}}, "hata"}]
//
// Değer kümeleri, öteki motorlardaki gibi, genişletilmiş FHIR ValueSet olarak yerel terminoloji sağlayıcısına
// verilir (terminology.NewInMemoryFHIRProvider). Verilmezse sağlayıcı yoktur; değer kümesi işlemleri hata verir.
//
// Değerlendirme zamanı "simdi" ile verilir. Go'da sıfır zaman (0001-01-01T00:00:00Z) "verilmedi" sayılır ve
// motor duvar saatini kullanır; bu an düzenekle sınanamaz.
//
// Motor paniği yakalanır: {t: "HATA", v: "PANIC: ..."}.
//
// Ana kütüphanede yalnız istenen ifadeler, aynı kütüphanede başvurdukları tanımlar ve bütün fonksiyonlar bırakılır.
// Ayrıştırma ya da çalışma zamanı hatasında ifadeler tek tek (yalnız o tanımla) yeniden denenir. Ayrıştırma
// hatası {t: "DERLEME", v: ileti}, çalışma zamanı hatası {t: "HATA", v: ileti} verir.
// Tek başına ayrıştırılamayan ya da "unsupported expression" veren tanım veriden bağımsızdır (statik): sonucu
// saklanır ve sonraki vakalarda kütüphaneden çıkarılır. Veriye bağlı hatalarda (ör. Message 'Error') tek tek
// deneme her vakada yinelenir.
package main

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"

	"github.com/google/cql"
	"github.com/google/cql/result"
	"github.com/google/cql/terminology"
)

type vaka struct {
	ID        string            `json:"id"`
	Kaynaklar map[string]string `json:"kaynaklar"`
	Simdi     *int64            `json:"simdi"`
}

type istek struct {
	Dir       string   `json:"dir"`
	Kutuphane string   `json:"kutuphane"`
	Ifadeler  []string `json:"ifadeler"`
	Vakalar   []vaka   `json:"vakalar"`

	Degerkumeleri map[string][][]string `json:"degerkumeleri"`
}

// Değer kümesi sağlayıcısı (istekte değer kümesi yoksa nil).
var terminoloji terminology.Provider

func saglayici(dk map[string][][]string) (terminology.Provider, error) {
	var jsonlar []string
	for url, kodlar := range dk {
		var icerik []map[string]string
		for _, k := range kodlar {
			if len(k) != 2 {
				return nil, fmt.Errorf("değer kümesi %s: [sistem, kod] bekleniyor", url)
			}
			icerik = append(icerik, map[string]string{"system": k[0], "code": k[1]})
		}
		vs := map[string]any{"resourceType": "ValueSet", "url": url, "expansion": map[string]any{"contains": icerik}}
		b, err := json.Marshal(vs)
		if err != nil {
			return nil, err
		}
		jsonlar = append(jsonlar, string(b))
	}
	return terminology.NewInMemoryFHIRProvider(jsonlar)
}

type satir struct {
	ID       string         `json:"id"`
	Degerler map[string]any `json:"degerler"`
	Hata     *string        `json:"hata"`
}

var (
	reInclude = regexp.MustCompile(`(?m)^\s*include\s+(?:"([^"]+)"|([A-Za-z_][A-Za-z0-9_.]*))`)
	reUsing   = regexp.MustCompile(`(?m)^\s*using\s+FHIR\b`)
	reDefine  = regexp.MustCompile(`^\s*define\b`)
	reDefAd   = regexp.MustCompile(`^\s*define\s+(?:(?:public|private)\s+)?(fluent\s+)?(function\s+)?(?:"([^"]+)"|([A-Za-z_][A-Za-z0-9_]*))`)
	reTirnak  = regexp.MustCompile(`"([^"]+)"`)
	reKelime  = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*`)
)

func kisalt(s string, n int) string {
	s = strings.ReplaceAll(s, "\n", " ")
	if len(s) > n {
		return s[:n]
	}
	return s
}

// Kütüphane metinlerini (dizindeki .cql + vakanın kaynakları) include kapanışıyla toplar.
func kutuphaneler(dir, ana string, kaynaklar map[string]string, anaMetin *string) (map[string]string, error) {
	out := map[string]string{}
	var gez func(ad string) error
	gez = func(ad string) error {
		if _, ok := out[ad]; ok {
			return nil
		}
		var metin string
		if ad == ana && anaMetin != nil {
			metin = *anaMetin
		} else if m, ok := kaynaklar[ad]; ok {
			metin = m
		} else if ad == "FHIRHelpers" {
			m, err := cql.FHIRHelpersLib("4.0.1")
			if err != nil {
				return err
			}
			metin = m
		} else {
			b, err := os.ReadFile(filepath.Join(dir, ad+".cql"))
			if err != nil {
				return fmt.Errorf("kütüphane bulunamadı: %s", ad)
			}
			metin = string(b)
		}
		out[ad] = metin
		for _, m := range reInclude.FindAllStringSubmatch(metin, -1) {
			inc := m[1]
			if inc == "" {
				inc = m[2]
			}
			if err := gez(inc); err != nil {
				return err
			}
		}
		return nil
	}
	return out, gez(ana)
}

// Motorun panikleri (ör. dize indeksinde sınır dışı) yakalanır ve "PANIC: ..." iletili çalışma zamanı hatası sayılır.
func calistir(ctx context.Context, libs map[string]string, ana string, simdi *int64) (sonuc map[string]result.Value, hata error, derleme bool) {
	defer func() {
		if r := recover(); r != nil {
			sonuc, hata, derleme = nil, fmt.Errorf("PANIC: %v", r), false
		}
	}()
	var metinler []string
	fhir := false
	for _, m := range libs {
		metinler = append(metinler, m)
		if reUsing.MatchString(m) {
			fhir = true
		}
	}
	cfg := cql.ParseConfig{}
	if fhir {
		dm, err := cql.FHIRDataModel("4.0.1")
		if err != nil {
			return nil, err, true
		}
		cfg.DataModels = [][]byte{dm}
	}
	elm, err := cql.Parse(ctx, metinler, cfg)
	if err != nil {
		return nil, err, true
	}
	ec := cql.EvalConfig{ReturnPrivateDefs: true, Terminology: terminoloji}
	if simdi != nil {
		ec.EvaluationTimestamp = time.UnixMilli(*simdi).UTC()
	} else {
		ec.EvaluationTimestamp = time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)
	}
	res, err := elm.Eval(ctx, nil, ec)
	if err != nil {
		return nil, err, false
	}
	for k, v := range res {
		if k.Name == ana {
			return v, nil, false
		}
	}
	return nil, fmt.Errorf("ana kütüphane sonuçta yok"), false
}

type blok struct {
	ad, metin string
	fonk      bool
}

func bloklar(metin string) (string, []blok) {
	satirlar := strings.Split(metin, "\n")
	var bas []string
	var bs []blok
	for _, s := range satirlar {
		if reDefine.MatchString(s) {
			m := reDefAd.FindStringSubmatch(s)
			ad := ""
			if m != nil {
				ad = m[3]
				if ad == "" {
					ad = m[4]
				}
			}
			bs = append(bs, blok{ad: ad, metin: s, fonk: m != nil && m[2] != ""})
		} else if len(bs) == 0 {
			bas = append(bas, s)
		} else {
			bs[len(bs)-1].metin += "\n" + s
		}
	}
	return strings.Join(bas, "\n"), bs
}

// Alt kütüphane metni: başlık + bütün fonksiyonlar + hedef tanımlar ve aynı kütüphanede başvurdukları tanımlar.
func hedefKumesi(metin string, hedefler []string) string {
	bas, bs := bloklar(metin)
	adlar := map[string]int{}
	for i, b := range bs {
		if !b.fonk {
			adlar[b.ad] = i
		}
	}
	gerek := map[int]bool{}
	var ekle func(i int)
	ekle = func(i int) {
		if gerek[i] {
			return
		}
		gerek[i] = true
		govde := bs[i].metin
		if j := strings.Index(govde, ":"); j >= 0 {
			govde = govde[j+1:]
		}
		for _, m := range reTirnak.FindAllStringSubmatch(govde, -1) {
			if k, ok := adlar[m[1]]; ok {
				ekle(k)
			}
		}
		for _, w := range reKelime.FindAllString(govde, -1) {
			if k, ok := adlar[w]; ok {
				ekle(k)
			}
		}
	}
	for _, h := range hedefler {
		if i, ok := adlar[h]; ok {
			ekle(i)
		}
	}
	var parcalar []string
	parcalar = append(parcalar, bas)
	for i, b := range bs {
		if b.fonk || gerek[i] {
			parcalar = append(parcalar, b.metin)
		}
	}
	return strings.Join(parcalar, "\n")
}

func deger(v result.Value) any {
	g := v.GolangValue()
	switch x := g.(type) {
	case nil:
		return nil
	case bool:
		return map[string]any{"t": "Boolean", "v": x}
	case int32:
		return map[string]any{"t": "Integer", "v": x}
	case int64:
		return map[string]any{"t": "Long", "v": strconv.FormatInt(x, 10)}
	case float64:
		return map[string]any{"t": "Decimal", "v": strconv.FormatFloat(x, 'f', -1, 64)}
	case string:
		return map[string]any{"t": "String", "v": x}
	case result.Quantity:
		return map[string]any{"t": "Quantity", "v": strconv.FormatFloat(x.Value, 'f', -1, 64), "u": string(x.Unit)}
	case result.Date, result.DateTime, result.Time:
		b, err := v.MarshalJSON()
		if err != nil {
			return map[string]any{"t": "?", "v": err.Error()}
		}
		var m struct {
			Type  string `json:"@type"`
			Value string `json:"value"`
		}
		_ = json.Unmarshal(b, &m)
		t := m.Type
		if i := strings.LastIndex(t, "."); i >= 0 {
			t = t[i+1:]
		}
		return map[string]any{"t": t, "v": m.Value}
	case result.Interval:
		return map[string]any{"t": "Interval", "low": deger(x.Low), "lowClosed": x.LowInclusive,
			"high": deger(x.High), "highClosed": x.HighInclusive}
	case result.List:
		out := []any{}
		for _, e := range x.Value {
			out = append(out, deger(e))
		}
		return map[string]any{"t": "List", "v": out}
	case result.Tuple:
		anahtar := []string{}
		for k := range x.Value {
			anahtar = append(anahtar, k)
		}
		sort.Strings(anahtar)
		m := map[string]any{}
		for _, k := range anahtar {
			m[k] = deger(x.Value[k])
		}
		return map[string]any{"t": "Tuple", "v": m}
	case result.Code:
		return map[string]any{"t": "Code", "code": x.Code, "system": x.System, "version": x.Version, "display": x.Display}
	default:
		return map[string]any{"t": fmt.Sprintf("%T", g), "v": fmt.Sprint(g)}
	}
}

func statikMi(v map[string]any) bool {
	switch v["t"] {
	case "DERLEME":
		return true
	case "HATA":
		return strings.Contains(fmt.Sprint(v["v"]), "unsupported expression")
	}
	return false
}

func main() {
	r := bufio.NewReader(os.Stdin)
	var ist istek
	if err := json.NewDecoder(r).Decode(&ist); err != nil {
		fmt.Fprintln(os.Stderr, "istek:", err)
		os.Exit(2)
	}
	if len(ist.Degerkumeleri) > 0 {
		t, err := saglayici(ist.Degerkumeleri)
		if err != nil {
			fmt.Fprintln(os.Stderr, "değer kümeleri:", err)
			os.Exit(2)
		}
		terminoloji = t
	}
	ctx := context.Background()
	var sonuc []satir
	statik := map[string]map[string]any{} // tanım -> veriden bağımsız hata sonucu
	for _, v := range ist.Vakalar {
		s := satir{ID: v.ID, Degerler: map[string]any{}}
		libs, err := kutuphaneler(ist.Dir, ist.Kutuphane, v.Kaynaklar, nil)
		if err != nil {
			h := kisalt(err.Error(), 500)
			s.Hata = &h
			sonuc = append(sonuc, s)
			continue
		}
		anaMetin := libs[ist.Kutuphane]
		var hedefler []string
		for _, ad := range ist.Ifadeler {
			if _, ok := statik[ad]; !ok {
				hedefler = append(hedefler, ad)
			}
		}
		alt := hedefKumesi(anaMetin, hedefler)
		libs0, err0 := kutuphaneler(ist.Dir, ist.Kutuphane, v.Kaynaklar, &alt)
		var degerler map[string]result.Value
		if err0 == nil {
			degerler, err, _ = calistir(ctx, libs0, ist.Kutuphane, v.Simdi)
		} else {
			err = err0
		}
		if err == nil {
			for _, ad := range ist.Ifadeler {
				if sv, ok := statik[ad]; ok {
					s.Degerler[ad] = sv
				} else if d, ok := degerler[ad]; ok {
					s.Degerler[ad] = deger(d)
				} else {
					s.Degerler[ad] = map[string]any{"t": "YOK"}
				}
			}
		} else {
			for _, ad := range ist.Ifadeler {
				if sv, ok := statik[ad]; ok {
					s.Degerler[ad] = sv
					continue
				}
				tek := hedefKumesi(anaMetin, []string{ad})
				libs1, err1 := kutuphaneler(ist.Dir, ist.Kutuphane, v.Kaynaklar, &tek)
				var dv map[string]any
				if err1 != nil {
					dv = map[string]any{"t": "DERLEME", "v": kisalt(err1.Error(), 300)}
				} else {
					d1, e1, der1 := calistir(ctx, libs1, ist.Kutuphane, v.Simdi)
					switch {
					case e1 != nil && der1:
						dv = map[string]any{"t": "DERLEME", "v": kisalt(e1.Error(), 300)}
					case e1 != nil:
						dv = map[string]any{"t": "HATA", "v": kisalt(e1.Error(), 300)}
					default:
						if d, ok := d1[ad]; ok {
							s.Degerler[ad] = deger(d)
						} else {
							s.Degerler[ad] = map[string]any{"t": "YOK"}
						}
						continue
					}
				}
				s.Degerler[ad] = dv
				if statikMi(dv) {
					statik[ad] = dv
				}
			}
		}
		sonuc = append(sonuc, s)
	}
	b, _ := json.Marshal(sonuc)
	os.Stdout.WriteString("@@SONUC@@")
	os.Stdout.Write(b)
}
