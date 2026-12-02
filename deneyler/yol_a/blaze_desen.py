"""Dördüncü soy Blaze (Clojure, samply/blaze 1.14.0) ile kâhin arasındaki sapmaların değer düzeyinde
desenlere bağlanması.

Girdi kipi (--girdi): "sabit" girdileri literal gömer (Blaze sabit alt ifadeleri derlemede değerlendirir); "opak"
literali `(if Now() > @1900-01-01T then L else L)` ile sarar ve çalışma zamanı değerlendiricisini sınar
(smt/blaze/blaze_motor.py). İki kip ayrı süreçte koşulur.

Vektörler:
  - OpT0, OpT2: gcql_desen.calis ile (google/cql §9 ile aynı yol; tohum 1);
  - OpT0b, OpT1, OpT4, OpT5: uc_motor_kahin.calis ile (A30 ile aynı yol; tohum 7). Değerlendirme saatine bağlı OpT5
    tanımları Blaze'de karşılaştırılmaz (`$cql` saati almıyor).

Desenler (motor değeri, desenin öngördüğü değere eşit olmalı; kodlar ayrışma kataloğundaki kodlarla aynı):
  L2_GECERSIZ_JSON      kâhin değeri eşi olmayan UTF-16 yarımı içeren bir dize; Blaze yanıtı geçersiz JSON
  L4_FARK_SURE          Date `difference in`: birim sınırı saymak yerine tam birim süresi (Java `.until`)
  L8_FARK_FAZLA         DateTime `difference in`: süre d ise d + işaret(d) (10:00Z -> 11:00Z saat farkı 2; d = 0 iken 0).
                        Kaynak: blaze/elm/date_time.clj, LocalDateTime difference-between, `(inc duration)`
  L5_NULL_LISTEDE       `null in liste`: null (spesifikasyon: listede null yoksa false)
  L6_CASE_NULL_ILK_DAL  seçicili case'te statik null seçici: derleyici seçiciyi "yok" sayıp aramalı case'e düşüyor,
                        null olmayan ilk `when` dalı seçiliyor (conditional_operators.clj, `(if comparand ...)`).
                        Yalnız seçici derlemede null'a indirgenince; opak kipte görünmez
  L7_CASE_ISTEKLI       derleme zamanı sabit katlama, hiç seçilmeyen daldaki sabit alt ifadenin hatasını yükseltiyor
                        (case bütün dalları derliyor; if yalnız koşulu sabitse budanıyor)
  D4G2_ACIK_NULL_SINIR  açık null sınırlı aralıkta üyelik null (kapalı taraf sonucu belirlese bile; cql-execution 3.3.2
                        D4 ve google/cql G2 ile aynı değer)
  D8_BIRLESTIR_NULL     Combine'da null eleman varsa sonuç null (cqf-js D8'in eleman kısmı)
  D10_AY_SONU           yıl/ay süresi ay sonu kırpması olmadan (Java ChronoUnit; cqf-js D10 ile aynı değer)
  D12_TASMA_NULL        tarih taşması hata yerine null (cql-execution D12 ile aynı)
  G5_YIL_10000          DateTime taşması 10000 yılı değeri (google/cql G5 ile aynı)
  L11_SUBSTRING_UZUNLUK Substring'in uzunluğu derlemede sabite inmiyorsa iç hata (ClassCastException): -eval
                        uzunluğu değerlendirmeden topluyor (string_operators.clj). Literal argümanlı ama katlanmayan ifadede de
                        (Substring('mg/mL', 0, PositionOf('/', 'mg/mL'))). OpT4'te uzunluk girdi olduğundan yalnız opak
                        kipte görünür; başlangıç dizini geçerliyse uzunluğun değerinden bağımsızdır (negatif uzunluk
                        dahil, bu yüzden opak kipte B12 görünmez)
  D9_AYIRICI_NULL_METIN Combine'da çalışma zamanında null olan ayırıcı "null" metni olarak yazılıyor ('anullb';
                        cql-execution D9 ile aynı değer). Statik null ayırıcıda derleyici ayırıcıyı yok sayıyor (doğru)
  B3_UZUNLUK_NULL       Length(null String) = 0 (ELM okuması)
  B4_SUBSTRING_UC       başlangıç dizini dize uzunluğuna eşit ya da büyük: null (bütün motorlar)
  B12_NEGATIF_UZUNLUK   Substring'de negatif uzunluk: Blaze iç hata (Java dizin istisnası)
  B13_KISA_DEVRE        and/or/implies'ta sonucu belirlemeyen işlenendeki hata yükselmiyor; Coalesce'te ilk null olmayan
                        argümandan sonrakiler değerlendirilmiyor (yalnız çalışma zamanı yolunda; sabit yolda katlayıcı
                        hatayı yükseltiyor). Spesifikasyon kısa devreyi zorunlu tutmuyor (Developer's Guide, Logical
                        Operators: "no expectation that an implementation respect short-circuit evaluation"); Coalesce
                        için hüküm yok. Kâhin istekli okumayı modelliyor. Belirsizlik, ayrışma değil.
Desteklenmeyen (karşılaştırma dışı): Message ("Unsupported ELM expression type"), skaler olmayan sonuçlar, çeviri
hataları (Blaze'in çevirmeni `Message`'ı null önem düzeyiyle çözemiyor).

Çalıştırma (smt/ dizininden; Blaze çalışırken):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/blaze_desen.py [--blaze http://localhost:8081/fhir]
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import sys
from pathlib import Path

YOL = Path(__file__).resolve().parent
sys.path.insert(0, str(YOL))
import gcql_desen as g  # noqa: E402
import uc_motor_kahin as u  # noqa: E402
import ceviri_dogrulama as t01  # noqa: E402
import ceviri_dogrulama_t5 as t5  # noqa: E402

H = 3_600_000
HATA = ("HATA",)


def _a(atama, ad):
    for k, v in atama.items():
        if k.endswith("." + ad):
            return v
    return None


def _yari_utf16(s):
    return isinstance(s, str) and any(0xD800 <= ord(c) <= 0xDFFF for c in s)


def _u16(s):
    return len(s.encode("utf-16-le")) // 2


def java_ay(a: dt.date, b: dt.date) -> int:
    """java.time.LocalDate.until(b, MONTHS): (paket2 - paket1) / 32, sıfıra doğru."""
    p1 = (a.year * 12 + a.month - 1) * 32 + a.day
    p2 = (b.year * 12 + b.month - 1) * 32 + b.day
    d = p2 - p1
    return d // 32 if d >= 0 else -((-d) // 32)


def _trunc(x, n):
    return x // n if x >= 0 else -((-x) // n)


def sinifla(ad, atama, s, x):
    """uc_motor_kahin yolu (OpT0b, OpT1, OpT4, OpT5). s: kâhin, x: Blaze (mdeger biçiminde)."""
    # --- dizeler (OpT4) ---
    if _yari_utf16(s) and isinstance(x, tuple) and x and x[0] == "?" and "GECERSIZ_JSON" in str(x):
        return "L2_GECERSIZ_JSON"
    if ad in ("Uzunluk", "UzunlukNull", "MetinIntUzunluk") and s is None and x == 0:
        return "B3_UZUNLUK_NULL"
    if ad in ("Alt", "AltUzun", "AltUzunlukta", "AltUzunDegisken") and x is None and s == "":
        s1 = "abc" if ad == "AltUzunlukta" else _a(atama, "S1")
        bas = 3 if ad == "AltUzunlukta" else (0 if ad == "AltUzunDegisken" else _a(atama, "I"))
        if s1 is not None and bas is not None and bas >= _u16(s1):
            return "B4_SUBSTRING_UC"
    s1 = _a(atama, "S1")
    if ad == "AltUzunDegisken" and x == HATA and s != HATA and u.blaze_motor.GIRDI_KIPI == "opak" and \
            s1 is not None and 0 < _u16(s1):
        return "L11_SUBSTRING_UZUNLUK"
    if ad == "AltUzunDegisken" and x == HATA and s == "" and (_a(atama, "I") or 0) < 0:
        return "B12_NEGATIF_UZUNLUK"
    if ad == "BirlestirAyiriciDegisken" and _a(atama, "S2") is None and isinstance(x, str) and \
            x == "null".join(e for e in (s1, "b") if e is not None) and x != s:
        return "D9_AYIRICI_NULL_METIN"
    if ad.startswith("Birlestir") and x is None and s is not None:
        elemanlar = [_a(atama, "S1"), _a(atama, "S2")] if ad in ("Birlestir", "BirlestirAyiricisiz") else [_a(atama, "S1")]
        if any(e is None for e in elemanlar):
            return "D8_BIRLESTIR_NULL"
    # --- zaman ve aralık (OpT1) ---
    if ad == "DiffH" and isinstance(x, int) and None not in (_a(atama, "T1"), _a(atama, "T2")):
        sure = _trunc(_a(atama, "T2") - _a(atama, "T1"), H)
        if x == sure + (sure > 0) - (sure < 0):
            return "L8_FARK_FAZLA"
    if ad in ("IntIkiAcik", "IntInOpenNull") and _a(atama, "Y") is None and x is None and isinstance(s, bool):
        return "D4G2_ACIK_NULL_SINIR"
    if ad == "TekNullAcik" and x is None and isinstance(s, bool):
        return "D4G2_ACIK_NULL_SINIR"
    # --- tarihler (OpT5) ---
    d1, d2 = _a(atama, "D1"), _a(atama, "D2")
    if ad in ("DurY", "DurMo", "AgeY", "AgeMo", "AgeLit", "DiffY", "DiffMo", "DiffWk") and isinstance(x, int):
        a = t5.tarih(d1) if ad != "AgeLit" else dt.date(2000, 2, 29)
        b = t5.tarih(d2) if ad != "AgeLit" else t5.tarih(d1)
        ay = java_ay(a, b)
        java = {"DurY": _trunc(ay, 12), "AgeY": _trunc(ay, 12), "AgeLit": _trunc(ay, 12), "DiffY": _trunc(ay, 12),
                "DurMo": ay, "AgeMo": ay, "DiffMo": ay, "DiffWk": _trunc((b - a).days, 7)}[ad]
        if x == java:
            return "L4_FARK_SURE" if ad.startswith("Diff") else "D10_AY_SONU"
    if s == HATA and ad in ("DTasma", "DTasmaAlt", "DTasmaYil", "DPlus1Mo", "DPlus1Y", "DMinus13Mo", "DPlus2Wk",
                            "DPlus10D", "DTMinusY", "DTPlusMo", "DIn", "DInOpen", "DStartOpen"):
        if x is None or (ad in ("DIn", "DInOpen") and x is False):
            return "D12_TASMA_NULL"
        if isinstance(x, tuple) and "10000-" in str(x):
            return "G5_YIL_10000"
    return None


def sinifla_gcql(ad, atama, z, z_hata, mj, m_hata, m, ctx):
    """gcql_desen.calis yolu (OpT0, OpT2)."""
    if isinstance(mj, dict) and (mj.get("t") == "DERLEME" or "unsupported expression" in str(mj.get("v"))):
        return "DESTEKSIZ"
    if ad == "Case2" and _a(atama, "X") is None and isinstance(m, str) and m == "a":
        return "L6_CASE_NULL_ILK_DAL"
    if ad == "InList" and _a(atama, "X") is None and m is None and z is False:
        return "L5_NULL_LISTEDE"
    b1 = _a(atama, "B1")
    if z_hata and not m_hata and b1 is not None:
        if (ad == "AndHata" and b1 is False and m is False) or (ad == "OrHata" and b1 is True and m is True) or \
                (ad == "ImpliesHata" and b1 is False and m is True):
            return "B13_KISA_DEVRE"
    if ad == "CaseHata" and not z_hata and m_hata and b1 is not True and "Invalid interval" in str(mj.get("v")):
        return "L7_CASE_ISTEKLI"
    x = _a(atama, "X")
    if ad == "CoalesceHata" and z_hata and not m_hata and x is not None and m == x:
        return "B13_KISA_DEVRE"
    return None


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--blaze", default="http://localhost:8081/fhir")
    ap.add_argument("--girdi", choices=["sabit", "opak"], default="sabit")
    ap.add_argument("--json", default=None, help="varsayılan: blaze_desen_<girdi>.json")
    ap.add_argument("--kutuphane", nargs="+", default=["OpT0", "OpT2", "OpT0b", "OpT1", "OpT4", "OpT5"],
                    help="yalnız bunlar koşulur; JSON varsa bu kütüphanelerin kayıtları değiştirilir")
    a = ap.parse_args()
    a.json = a.json or str(YOL / f"blaze_desen_{a.girdi}.json")
    os.environ["BLAZE_URL"] = a.blaze
    u.blaze_motor.GIRDI_KIPI = a.girdi  # iki yol (gcql_desen ve uc_motor_kahin) aynı modül nesnesini kullanır
    print(f"girdi kipi: {a.girdi}", flush=True)
    tum = []
    for k in [x for x in ("OpT0", "OpT2") if x in a.kutuphane]:
        r = g.calis(k, 1, 100, motor="blaze", sinifla=sinifla_gcql)
        desteksiz = r["desen"].pop("DESTEKSIZ", 0)
        desteksiz_tanim = {ad: d["DESTEKSIZ"] for ad, d in r["tanim_desen"].items() if d.get("DESTEKSIZ")}
        r["desteksiz_sapma_disi"] = desteksiz
        r["sapma"] -= desteksiz
        for ad in list(r["tanim_desen"]):
            r["tanim_desen"][ad].pop("DESTEKSIZ", None)
            if not r["tanim_desen"][ad]:
                del r["tanim_desen"][ad]
        tum.append({"kutuphane": k, "girdi_kipi": a.girdi, "yol": "gcql_desen (tohum 1)", "motor": r["motor_surumu"], "vaka": r["vaka"],
                    "karsilastirma": r["karsilastirma"] - desteksiz, "desteksiz": desteksiz, "sapma": r["sapma"],
                    "desen": r["desen"], "tanim_desen": r["tanim_desen"], "desteksiz_tanim": desteksiz_tanim,
                    "ornek": {x: y for x, y in r["ornek"].items() if not x.endswith("DESTEKSIZ")}})
        print(f"== {k}: vaka {r['vaka']}, karşılaştırma {r['karsilastirma'] - desteksiz}, desteksiz {desteksiz}, "
              f"sapma {r['sapma']}, desen {r['desen']}", flush=True)
    u.BLAZE_URL = a.blaze
    u.MOTORLAR[:] = ["blaze"]
    u.TEKIL_SINIFLA = sinifla
    for k in [x for x in ("OpT0b", "OpT1", "OpT4", "OpT5") if x in a.kutuphane]:
        r = u.calis(k, 7, 300)
        bt = r["blaze_tekil"]
        tum.append({"kutuphane": k, "girdi_kipi": a.girdi, "yol": "uc_motor_kahin (tohum 7)", "motor": r["motorlar"]["blaze"], "vaka": r["vaka"],
                    "karsilastirma": bt["desteklenen_cift"], "desteksiz": r["cift"] - bt["desteklenen_cift"],
                    "sapma": bt["sapma"], "desen": bt.get("desen", {}), "tanim_desen": bt.get("desen_tanim", {}),
                    "ornek": bt.get("desen_ornek", {}), "tanilama": r.get("blaze_tanilama")})
        print(f"== {k}: vaka {r['vaka']}, karşılaştırma {bt['desteklenen_cift']}, desteksiz "
              f"{r['cift'] - bt['desteklenen_cift']}, sapma {bt['sapma']}, desen {bt.get('desen')}", flush=True)
        if bt.get("desen", {}).get("aciklanamayan"):
            for x, y in bt["desen_ornek"].items():
                if x.endswith("|aciklanamayan"):
                    print(f"   ! {x}: {y[0]}"[:300], flush=True)
    if Path(a.json).exists() and set(a.kutuphane) != {"OpT0", "OpT2", "OpT0b", "OpT1", "OpT4", "OpT5"}:
        eski = json.loads(Path(a.json).read_text(encoding="utf-8"))
        yeni = {x["kutuphane"]: x for x in tum}
        tum = [yeni.pop(x["kutuphane"], x) for x in eski] + list(yeni.values())
    Path(a.json).write_text(json.dumps(tum, indent=1, ensure_ascii=True), encoding="utf-8")


if __name__ == "__main__":
    main()
