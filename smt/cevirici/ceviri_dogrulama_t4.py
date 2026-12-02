"""Dize işlemlerinin (v0.2) çeviri doğrulaması: ELM->Z3 çevirisi ile CQL motorlarının diferansiyel karşılaştırması.

Stub `GirdiS` kütüphanesi (testler/cql/GirdiS.cql) iki dize, bir Integer, bir Boolean ve bir Decimal içerir. Her
vaka bu kütüphanenin literal değerli bir kopyasıdır. Test kütüphanesi `OpT4`.

İki tür tanım vardır:
- tam modellenenler (Z3 dize kuramında karşılığı olan işlemler): sonuç somut değere indirgenir ve motorla
  karşılaştırılır;
- yorumlanmamış fonksiyon (UF) içerenler (Upper, Lower, Matches, Decimal ToString): sonuç somut değildir.
  Ölçüt tutarlılıktır: motorun değeri çeviriye uyan bir fonksiyon yorumuyla elde edilebilir mi? Her vaka ayrı
  denetlenir; ayrıca bir tanımın bütün vakaları tek çözücüde birlikte denetlenir (tek fonksiyon yorumu).

Vektörler: aday değerlerin kartezyen çarpımı (sınırlı) ve sonucun her davranışı için çözücü modelleri.
Aday dizeler boş dize, tekrar eden alt dizeler, büyük harf, tırnak, ters bölü, BMP dışı karakter içerir.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/ceviri_dogrulama_t4.py --motor cqf-js|cql-execution [--json DOSYA]
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceviri_dogrulama import ARAC, CQL, esit, motor_degeri, motor_surumu, motoru_calistir  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici, D, _somut, _varsayilan, dize_py, dize_val  # noqa: E402

KUTUPHANE, GIRDI = "OpT4", "GirdiS"
ARAYUZ = {"S1": "String", "S2": "String", "I": "Integer", "B": "Boolean", "R": "Decimal"}

TERS_BOLU = chr(92)
ADAY_DIZE = [None, "", "a", "b", "ab", "ba", "aba", "abc", "A", "Ab", " a ", "a,b", "ç", chr(0x1F600),
             "a" + chr(0x1F600) + "b", "a.b", "123", "-5", "'", TERS_BOLU, "x" + TERS_BOLU + "u{41}"]
ADAY_INT = [None, -5, -1, 0, 1, 2, 3, 4, 10, 123]
ADAY_BOOL = [None, True, False]
ADAY_DEC = [None, Fraction(0), Fraction(3, 2), Fraction(-9, 4), Fraction(1, 10**8)]
ADAYLAR = {"String": ADAY_DIZE, "Integer": ADAY_INT, "Boolean": ADAY_BOOL, "Decimal": ADAY_DEC}


def cql_dize(s: str) -> str:
    return "'" + s.replace(TERS_BOLU, TERS_BOLU * 2).replace("'", TERS_BOLU + "'") + "'"


def literal(tip, val):
    if val is None:
        return f"null as {tip}"
    if tip == "String":
        return cql_dize(val)
    if tip == "Boolean":
        return "true" if val else "false"
    if tip == "Integer":
        return str(int(val))
    if tip == "Decimal":
        f = Fraction(val)
        s = f"{float(f):.8f}".rstrip("0")
        return s + "0" if s.endswith(".") else s
    raise ValueError(tip)


def stub(atama: dict) -> str:
    satirlar = [f"library {GIRDI} version '0.1.0'"]
    for ad, tip in ARAYUZ.items():
        satirlar.append(f'define "{ad}": {literal(tip, atama.get(f"{GIRDI}.{ad}"))}')
    return "\n".join(satirlar)


# ---- vektörler ----
def _alfabe():
    return z3.Star(z3.Union(z3.Range("a", "c"), z3.Re("A"), z3.Re(","), z3.Re(dize_val(chr(0x1F600)))))


def cozucu_vektorleri(d: D, serbest: dict, rng, n_her=2):
    hedefler = [d.nul, z3.Not(d.nul)]
    if d.tip == "Boolean":
        hedefler = [d.nul, z3.And(z3.Not(d.nul), d.v), z3.And(z3.Not(d.nul), z3.Not(d.v))]
    elif d.tip == "Integer":
        hedefler += [z3.And(z3.Not(d.nul), d.v == -1), z3.And(z3.Not(d.nul), d.v == 0)]
    elif d.tip == "String":
        hedefler += [z3.And(z3.Not(d.nul), d.v == z3.StringVal(""))]
    vektorler = []
    for h in hedefler:
        s = z3.Solver()
        s.set("random_seed", rng.randint(0, 10_000))
        s.set("timeout", 5000)
        s.add(h)
        for x in serbest.values():
            if x.tip == "String":
                s.add(z3.Length(x.v) <= 5, z3.InRe(x.v, _alfabe()))
            elif x.tip == "Integer":
                s.add(x.v >= -10, x.v <= 10)
            elif x.tip == "Decimal":
                s.add(z3.IsInt(x.v * 100), x.v >= -100, x.v <= 100)
        for _ in range(n_her):
            if s.check() != z3.sat:
                break
            m = s.model()
            vek, engel = {}, []
            for ad, x in serbest.items():
                nul = z3.is_true(m.eval(x.nul, model_completion=True))
                engel.append(x.nul != m.eval(x.nul, model_completion=True))
                if nul:
                    vek[ad] = None
                    continue
                val = m.eval(x.v, model_completion=True)
                engel.append(x.v != val)
                vek[ad] = (dize_py(val) if x.tip == "String" else z3.is_true(val) if x.tip == "Boolean"
                           else val.as_long() if x.tip == "Integer"
                           else Fraction(val.numerator_as_long(), val.denominator_as_long()))
            vektorler.append(vek)
            s.add(z3.Or(engel) if engel else z3.BoolVal(False))
    return vektorler


# ---- somutlaştırma ----
def ikame(atama: dict, serbest: dict) -> list:
    alt = []
    for ad, s in serbest.items():
        val = atama.get(ad)
        if not (z3.is_true(s.nul) or z3.is_false(s.nul)):
            alt.append((s.nul, z3.BoolVal(val is None)))
        if val is None:
            alt.append((s.v, _varsayilan(s.tip)))
        elif s.tip == "String":
            alt.append((s.v, dize_val(val)))
        elif s.tip == "Boolean":
            alt.append((s.v, z3.BoolVal(bool(val))))
        elif s.tip == "Integer":
            alt.append((s.v, z3.IntVal(int(val))))
        elif s.tip == "Decimal":
            alt.append((s.v, z3.RealVal(str(Fraction(val)))))
    return alt


def _deger_terimi(tip, val):
    if tip == "String":
        return dize_val(val)
    if tip == "Boolean":
        return z3.BoolVal(bool(val))
    if tip == "Integer":
        return z3.IntVal(int(val))
    raise ValueError(tip)


def somut(t):
    """Kapalı terim somut sabit mi (UF uygulaması kalmamış mı)?"""
    return z3.is_true(t) or z3.is_false(t) or z3.is_int_value(t) or z3.is_rational_value(t) or z3.is_string_value(t)


def python_degeri(tip, t):
    if tip == "String":
        return dize_py(t)
    if tip == "Boolean":
        return z3.is_true(t)
    if tip == "Integer":
        return t.as_long()
    raise ValueError(tip)


# ---- uyuşmazlık desenleri ----
# Bilinen motor–spesifikasyon ayrışmaları ve spesifikasyon belirsizlikleri. Her desen yalnız kendi tanımında ve
# kendi girdi koşulunda geçerlidir; desene uymayan her uyuşmazlık "açıklanamayan" sayılır.
DESENLER = {
    "LENGTH_NULL_HATA": "Length'e değişkenden gelen null dize: motor çalışma zamanı hatası veriyor "
                        "(beklenen null; tipli null literalde motor null veriyor)",
    "SUBSTRING_UZUNLUKTA": "Substring başlangıcı dize uzunluğuna eşit: resmi testlere göre boş dize; motor null veriyor",
    "LASTPOS_BOS_DESEN": "LastPositionOf boş desen: Ek B dize uzunluğunu der; motor farklı değer veriyor",
    "COMBINE_NULL_ELEMAN": "Combine: null eleman yok sayılmalı; motor sonucu null veriyor",
    "COMBINE_NULL_AYIRICI_NULL": "Combine: null ayırıcı yok sayılmalı; motor sonucu null veriyor",
    "COMBINE_NULL_AYIRICI_METIN": "Combine: null ayırıcı yok sayılmalı; motor 'null' metnini ayırıcı yapıyor",
    # google-cql (interpreter/operator_string.go, b9169cc)
    "G11_UTF8_BAYT": "Length, PositionOf, LastPositionOf ve indeksleyicinin sınır denetimi UTF-8 bayt sayıyor (Ek B: "
                     "karakter sayısı); indeks kod noktası sayısı ile bayt sayısı arasındaysa motor hatası (panik)",
    "B5_KOD_NOKTASI": "Substring ve indeksleyici kod noktası sayıyor; çevirici UTF-16 kod birimi modelliyor (B5: "
                      "karakter birimi tanımsız; yalnız BMP dışı karakterde ayrışır)",
    "B12_SUBSTRING_UZUNLUK": "Substring'te length null ya da negatif: Ek B hüküm vermiyor; çevirici, cqf-js ve "
                             "cql-execution null uzunluğu verilmemiş sayıyor, negatifte boş dize; motor null veriyor",
    "G12_COMBINE_AYIRICI": "Combine null elemanı atlıyor ama ayırıcısını yazıyor ({'a', null} -> 'a,'); bütün elemanlar "
                           "null ise null yerine boş dize",
}


def u16(s: str) -> int:
    """Dizenin UTF-16 kod birimi sayısı (çevirinin ve motorların Length'i)."""
    return len(s.encode("utf-16-le", "surrogatepass")) // 2


def _go_combine(elemanlar, ayirici):
    """google-cql evalCombine: null eleman atlanır, ama ayırıcı her elemandan sonra (sonuncu hariç) yazılır."""
    out = ""
    for k, e in enumerate(elemanlar):
        if e is None:
            continue
        out += e + (ayirici if k < len(elemanlar) - 1 else "")
    return out


def desen_gcql(ad: str, girdi: dict, z, motor):
    """google-cql'e özgü desenler (kök nedenler interpreter/operator_string.go'da doğrulandı)."""
    s1, s2, i = girdi.get("S1"), girdi.get("S2"), girdi.get("I")
    bayt = (lambda s: s.encode("utf-8", "surrogatepass"))
    if ad == "Uzunluk" and s1 is not None and motor == len(bayt(s1)) != u16(s1):
        return "G11_UTF8_BAYT"
    if ad in ("Konum", "SonKonum") and s1 is not None and s2 is not None:
        if motor == (bayt(s1).find(bayt(s2)) if ad == "Konum" else bayt(s1).rfind(bayt(s2))):
            return "G11_UTF8_BAYT"
    if ad == "Indeks" and s1 is not None and i is not None:
        if motor == "HATA" and len(s1) <= i < len(bayt(s1)):
            return "G11_UTF8_BAYT"
        if 0 <= i < len(s1) and motor == s1[i] and len(s1) != u16(s1):
            return "B5_KOD_NOKTASI"
    if ad in ("Alt", "AltUzun") and s1 is not None and i is not None and len(s1) != u16(s1):
        if len(s1) == 0 and i == 0:
            go = ""
        elif i < 0 or i >= len(s1):
            go = None
        else:
            go = s1[i:] if ad == "Alt" else s1[i:i + 2]
        if motor == go:
            return "B5_KOD_NOKTASI"
    if ad == "AltUzunDegisken" and s1 and (i is None or i < 0) and motor is None:
        return "B12_SUBSTRING_UZUNLUK"
    if ad == "AltUzunDegisken" and s1 and i is not None and i >= 0 and len(s1) != u16(s1) and motor == s1[:i]:
        return "B5_KOD_NOKTASI"
    combine = {"Birlestir": ([s1, s2], True, ","), "BirlestirAyiricisiz": ([s1, s2], False, ""),
               "BirlestirHepsiNull": ([s1, s1], False, ""), "BirlestirAyiriciDegisken": ([s1, "b"], True, s2)}.get(ad)
    if combine:
        elemanlar, ayirici_var, ayirici = combine
        if ayirici_var and ayirici is None:
            return "COMBINE_NULL_AYIRICI_NULL" if motor is None else None
        if motor == _go_combine(elemanlar, ayirici):
            return "G12_COMBINE_AYIRICI"
    return None


def desen(ad: str, girdi: dict, z, motor, motor_adi: str | None = None):
    s1, s2, i = girdi.get("S1"), girdi.get("S2"), girdi.get("I")
    if motor_adi == "google-cql":
        ds = desen_gcql(ad, girdi, z, motor)
        if ds:
            return ds
    if ad in ("Uzunluk", "MetinIntUzunluk") and motor == "HATA" and z is None and \
            (s1 if ad == "Uzunluk" else i) is None:
        return "LENGTH_NULL_HATA"
    baslangic = {"Alt": (s1, i), "AltUzun": (s1, i), "AltUzunDegisken": (s1, 0), "AltUzunlukta": ("abc", 3)}.get(ad)
    if baslangic and baslangic[0] is not None and baslangic[1] == u16(baslangic[0]) and z == "" and motor is None:
        return "SUBSTRING_UZUNLUKTA"
    if ad == "SonKonum" and s2 == "" and s1 is not None and z == u16(s1) and motor == u16(s1) - 1:
        return "LASTPOS_BOS_DESEN"
    elemanlar = {"Birlestir": [s1, s2], "BirlestirAyiricisiz": [s1, s2], "BirlestirAyiriciDegisken": [s1, "b"]}.get(ad)
    if elemanlar is not None:
        if motor is None and z is not None and None in elemanlar:
            return "COMBINE_NULL_ELEMAN"
        if ad == "BirlestirAyiriciDegisken" and s2 is None and z is not None:
            if motor is None:
                return "COMBINE_NULL_AYIRICI_NULL"
            if motor == "null".join(e for e in elemanlar if e is not None):
                return "COMBINE_NULL_AYIRICI_METIN"
    return None


def dogrula(tohum: int, motor: str, carpim_siniri: int = 500):
    elm_dizini = Path(tempfile.mkdtemp(prefix="elm_t4_"))
    try:
        return _dogrula(elm_dizini, random.Random(tohum), motor, carpim_siniri)
    finally:
        shutil.rmtree(elm_dizini, ignore_errors=True)


def _dogrula(elm_dizini, rng, motor, carpim_siniri):
    subprocess.run(["node", str(ARAC), "cevir", "--dir", str(CQL), "--out", str(elm_dizini), GIRDI, KUTUPHANE],
                   check=True, capture_output=True, cwd=ARAC.parent)
    elm = json.loads((elm_dizini / f"{KUTUPHANE}.json").read_text(encoding="utf-8"))["library"]
    degiskenler = {f"{GIRDI}.{a}": t for a, t in ARAYUZ.items()}

    terimler, disi, uf_tanimlar, vektorler = {}, {}, [], []
    for s in elm["statements"]["def"]:
        ad = s["name"]
        cv = Cevirici(elm_dizini, KUTUPHANE, soyut=(GIRDI,))
        try:
            d = cv.tanim(ad)
        except AltKumeDisi as e:
            disi[ad] = str(e)
            continue
        terimler[ad] = (d, cv.serbest)
        if cv._uf:
            uf_tanimlar.append(ad)
        listeler = [[(a, v) for v in ADAYLAR[x.tip]] for a, x in cv.serbest.items()]
        carpim = list(itertools.product(*listeler))
        if len(carpim) > carpim_siniri:
            carpim = rng.sample(carpim, carpim_siniri)
        vektorler.extend(dict(c) for c in carpim)
        vektorler.extend(cozucu_vektorleri(d, cv.serbest, rng))

    gorulen, essiz = set(), []
    for v in vektorler:
        tam = {a: v.get(a, rng.choice(ADAYLAR[t])) for a, t in degiskenler.items()}
        k = tuple(sorted((a, repr(x)) for a, x in tam.items()))
        if k not in gorulen:
            gorulen.add(k)
            essiz.append(tam)

    vakalar = [{"id": str(i), "kaynaklar": {GIRDI: stub(v)}} for i, v in enumerate(essiz)]
    ifadeler = list(terimler)
    sonuc = motoru_calistir(KUTUPHANE, ifadeler, vakalar, motor=motor)

    rapor = {ad: {"vektor": 0, "uyusmazlik": 0, "uf": ad in uf_tanimlar, "desen": {}, "aciklanamayan": 0,
                  "ornekler": []} for ad in ifadeler}
    birlikte = {ad: z3.Solver() for ad in uf_tanimlar}
    motor_hatalari = []
    for v, r in zip(essiz, sonuc):
        if r["hata"]:
            motor_hatalari.append({"vektor": {a: repr(x) for a, x in v.items()}, "hata": r["hata"]})
            continue
        for ad in ifadeler:
            d, serbest = terimler[ad]
            mj = r["degerler"].get(ad)
            if isinstance(mj, dict) and mj.get("t") == "DERLEME":  # motor tanımı ayrıştıramıyor (google-cql)
                rapor[ad]["desteksiz"] = rapor[ad].get("desteksiz", 0) + 1
                continue
            atama = {a: v.get(a) for a in serbest}
            alt = ikame(atama, serbest)
            rapor[ad]["vektor"] += 1
            nul, val = _somut(d.nul, alt), _somut(d.v, alt)
            kapali = somut(nul) and (z3.is_true(nul) or somut(val))
            if isinstance(mj, dict) and mj.get("t") == "HATA":
                # Dize işlemlerinde çalışma zamanı hatası koşulu yok: motor hatası her zaman uyuşmazlıktır.
                ok, beklenen = False, "HATA"
                z = (None if z3.is_true(nul) else python_degeri(d.tip, val)) if kapali else "değer"
            else:
                beklenen = motor_degeri(mj)
                if kapali:
                    z = None if z3.is_true(nul) else python_degeri(d.tip, val)
                    ok = esit(z, beklenen)
                else:
                    kosul = nul if beklenen is None else z3.And(z3.Not(nul), val == _deger_terimi(d.tip, beklenen))
                    tek = z3.Solver()
                    tek.add(kosul)
                    ok = tek.check() == z3.sat
                    z = "tutarlı" if ok else "tutarsız"
                    birlikte[ad].add(kosul)
            if not ok:
                rapor[ad]["uyusmazlik"] += 1
                ds = desen(ad, {a.split(".")[-1]: x for a, x in atama.items()}, z, beklenen, motor)
                if ds:
                    rapor[ad]["desen"][ds] = rapor[ad]["desen"].get(ds, 0) + 1
                else:
                    rapor[ad]["aciklanamayan"] += 1
                if len(rapor[ad]["ornekler"]) < 25 and (not ds or len(rapor[ad]["ornekler"]) < 5):
                    rapor[ad]["ornekler"].append({"girdi": {a.split(".")[-1]: repr(x) for a, x in atama.items()},
                                                  "z3": repr(z), "motor": repr(beklenen), "desen": ds})
    for ad, s in birlikte.items():
        rapor[ad]["birlikte_tutarli"] = s.check() == z3.sat
    return {"kutuphane": KUTUPHANE, "motor": motor, "motor_surumu": motor_surumu(motor), "vaka_sayisi": len(essiz),
            "tanimlar": rapor, "alt_kume_disi": disi, "motor_hatalari": motor_hatalari[:5],
            "motor_hata_sayisi": len(motor_hatalari)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--motor", choices=["cqf-js", "cql-execution", "google-cql"], default="cqf-js")
    ap.add_argument("--tohum", type=int, default=11)
    ap.add_argument("--carpim", type=int, default=500, help="tanım başına kartezyen çarpımdan en çok vektör")
    ap.add_argument("--json")
    ap.add_argument("--sifir-bekle", action="store_true",
                    help="açıklanamayan uyuşmazlık, UF tutarsızlığı ya da motor hatası varsa çıkış kodu 1")
    a = ap.parse_args()
    r = dogrula(a.tohum, a.motor, a.carpim)
    tanimlar = r["tanimlar"].values()
    toplam_k = sum(t["vektor"] for t in tanimlar)
    toplam_u = sum(t["uyusmazlik"] for t in tanimlar)
    acik = sum(t["aciklanamayan"] for t in tanimlar)
    uf_tutarsiz = [ad for ad, t in r["tanimlar"].items() if t["uf"] and not t.get("birlikte_tutarli", True)]
    desen_say = {}
    for t in tanimlar:
        for d, c in t["desen"].items():
            desen_say[d] = desen_say.get(d, 0) + c
    r["desen_ozeti"], r["aciklanamayan"] = desen_say, acik
    print(f"{r['kutuphane']} | motor {r['motor']} {r['motor_surumu']} | vaka {r['vaka_sayisi']} | "
          f"tanım {len(r['tanimlar'])} | karşılaştırma {toplam_k} | uyuşmazlık {toplam_u} | açıklanamayan {acik} | "
          f"UF tutarsız {len(uf_tutarsiz)} | alt küme dışı {len(r['alt_kume_disi'])} | motor hatası {r['motor_hata_sayisi']}")
    for d, c in sorted(desen_say.items()):
        print(f"  desen {d}: {c}  ({DESENLER[d]})")
    for ad, t in r["tanimlar"].items():
        if t["aciklanamayan"] or ad in uf_tutarsiz:
            print(f"  AÇIKLANAMAYAN {ad}: {t['aciklanamayan']}/{t['vektor']}")
            for o in [o for o in t["ornekler"] if not o["desen"]][:3]:
                print(f"      {o['girdi']} -> z3 {o['z3']} | motor {o['motor']}")
    for ad, neden in r["alt_kume_disi"].items():
        print(f"  alt küme dışı {ad}: {neden}")
    if a.json:
        Path(a.json).write_text(json.dumps(r, ensure_ascii=False, indent=1), encoding="utf-8")
    if a.sifir_bekle and (acik or uf_tutarsiz or r["motor_hata_sayisi"] or r["alt_kume_disi"]):
        sys.exit(1)


if __name__ == "__main__":
    main()
