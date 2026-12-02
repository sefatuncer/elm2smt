# gcql_motor: üçüncü motor soyu (google/cql, Go)

`google/cql` deneysel bir CQL motorudur (Go; Apache-2.0). Kendi ayrıştırıcısı vardır, ELM ve cqframework çevirmenini kullanmaz. Bu yüzden cqf-js (Kotlin/JS çevirmen + motor) ve cql-execution'dan (JS motor; ELM'yi cqframework çevirmeni üretir) bağımsız bir soydur.

`main.go`, motoru `cql_arac.mjs degerlendir` ile aynı istek/yanıt biçiminde çalıştırır:
- İstek stdin'den gelir; yanıt `@@SONUC@@` ardından JSON olarak döner.
- Ayrıştırma hatası `{t: "DERLEME"}` döner, çalışma zamanı hatası `{t: "HATA"}`.
- Motor paniği `{t: "HATA", v: "PANIC: ..."}` döner.
- Hata durumunda ifadeler tek tek yeniden denenir. Her denemede ana kütüphanede yalnız o tanım, başvurduğu tanımlar ve fonksiyonlar bırakılır (`hedefKumesi`).
- **Durağan hataların öğrenilmesi:** Bir tanımın sonucu vakadan bağımsızsa (ayrıştırma hatası ya da "unsupported expression"), ilk vakada kaydedilir. Sonraki vakalarda o tanım kütüphaneye konmaz, kayıtlı yanıt döner. Böylece desteklenmeyen tek bir tanım her vakada bütün kütüphanenin tek tek yeniden denenmesine yol açmaz. 200 vakalık ölçümde süre 1,62 s'den 0,56 s'ye indi. OpT0–OpT2'de sonuçlar önceki sürümle birebir aynı: 10.729 vakada 288.531 karşılaştırma, tanım başına uyuşmazlık sayısında fark 0.

- **Değer kümeleri:** İstek isteğe bağlı bir `degerkumeleri` alanı alabilir: `{"<ValueSet url>": [[system, code], ...]}`. Düzenek bunları genişletilmiş FHIR ValueSet kaynaklarına çevirip motora bellek içi sağlayıcıyla verir (`terminology.NewInMemoryFHIRProvider`). Alan yoksa sağlayıcı verilmez; o durumda `InValueSet` motoru paniğe sokar (düzenek yakalar).
- **Değerlendirme anı:** `simdi` (Unix ms) motora değerlendirme zamanı olarak verilir. Go'da sıfır zaman (0001-01-01T00:00:00Z) "verilmedi" sayılır ve motor duvar saatini kullanır (`cql.go`, `IsZero`). Bu an düzenekle sınanamaz; bu vakalar karşılaştırmanın dışında tutulmalıdır.

Doğrulama betikleri motoru `--motor google-cql` ile kullanır (`../cevirici/ceviri_dogrulama*.py`). İkili dosyanın yolu `GCQL_MOTOR` ortam değişkeniyle değiştirilebilir. Varsayılan yol Windows'ta `gcql_motor.exe`, ötekilerde `gcql_motor`.

## Derleme (Docker; Go kurulumu gerekmez)

```sh
docker run --rm -v "$PWD:/src" -w /src golang:1.27.1-trixie sh -c 'gofmt -l . ; go vet . && go mod download && GOOS=windows GOARCH=amd64 go build -trimpath -o gcql_motor.exe . && go build -trimpath -o gcql_motor .'
```

`-trimpath`, derleme makinesinin yerel yollarını ikili dosyaya gömmez.

Sürüm `go.mod` dosyasında sabittir: `github.com/google/cql` commit `b9169ccd54a3` (2026-08-14).
