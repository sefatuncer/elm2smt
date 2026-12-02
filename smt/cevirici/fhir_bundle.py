"""Karşı örnekten FHIR R4 Bundle üretimi ve FHIR verisi üzerinden yeniden oynatma.

Karar mantığı veriye soyut bir katman üzerinden erişir (stub `Girdi` ya da gerçek veri kütüphanesi). SMT
karşı örneği bu katmanın tanımlarına değer atar (ör. {"Girdi.X": 5, "Girdi.T1": None}). Bu modül:

1. `bundle_uret`: atamayı, veri katmanının eşleme dosyasına (`*.esleme.json`) göre bir FHIR Bundle'a çevirir.
   Null değer kaynağın hiç üretilmemesidir. Bir değer FHIR'de temsil edilemiyorsa (ör. varlık sorgusuna
   null, JSON sayısının taşıyamadığı Decimal hassasiyeti) `TemsilEdilemez` fırlatılır: bu karşı örnek o veri
   katmanıyla gerçekleşemez.
2. `gidis_donus`: veri kütüphanesini Bundle üzerinde cql-execution + cql-exec-fhir ile çalıştırır ve
   tanımların karşı örnekteki değerleri verip vermediğini denetler.
3. `yeniden_oynat_fhir`: karar kütüphanesinin stub içe aktarımını FHIR veri katmanıyla değiştirir ve
   özelliği Bundle üzerinde değerlendirir (uçtan uca yeniden oynatma).

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/fhir_bundle.py [--vaka 300] [--bundle-dizini DIZIN]
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import random
import re
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceviri_dogrulama import CQL, GIRDI, esit, motor_degeri, motoru_calistir  # noqa: E402

ESLEME = CQL / "VeriFhir.esleme.json"
EPOCH = dt.datetime(1970, 1, 1)
INT_MIN, INT_MAX = -(2 ** 31), 2 ** 31 - 1
JSON_HANE = 15  # IEEE 754 çift duyarlıklı sayının kayıpsız taşıdığı ondalık hane sayısı
ZORUNLU = {"Observation": {"status": "final"}, "Procedure": {"status": "completed"}, "Condition": {}}


class TemsilEdilemez(Exception):
    """Atama, verilen veri katmanı ve eşlemeyle bir FHIR Bundle olarak gerçekleştirilemiyor."""


def esleme_oku(yol: Path = ESLEME) -> dict:
    return json.loads(Path(yol).read_text(encoding="utf-8"))


def fhir_tarih(ms: int) -> str:
    t = EPOCH + dt.timedelta(milliseconds=ms)
    return f"{t.year:04d}-{t.month:02d}-{t.day:02d}T{t.hour:02d}:{t.minute:02d}:{t.second:02d}.{t.microsecond // 1000:03d}Z"


def fhir_ondalik(v: Fraction) -> float:
    """Decimal değeri JSON sayısına çevirir. 8 haneden ince ya da 15 anlamlı haneden uzun değer kayıpsız
    taşınamaz (FHIR JSON decimal'i sayı olarak yazar; JS ayrıştırıcıları çift duyarlıklı okur)."""
    v = Fraction(v)
    olcekli = v * 10 ** 8
    if olcekli.denominator != 1:
        raise TemsilEdilemez(f"Decimal 8 haneden ince: {v}")
    n = abs(olcekli.numerator)
    hane = len(str(n).rstrip("0") or "0")
    if hane > JSON_HANE:
        raise TemsilEdilemez(f"Decimal {hane} anlamlı hane; JSON sayısı {JSON_HANE} haneyi kayıpsız taşır")
    return float(v)


def _deger_ogesi(tip: str, alan: str, v):
    if tip == "Integer":
        if isinstance(v, bool) or not INT_MIN <= int(v) <= INT_MAX:
            raise TemsilEdilemez(f"Integer aralık dışı: {v}")
        deger = int(v)
    elif tip == "Decimal":
        deger = fhir_ondalik(v)
    elif tip == "Boolean":
        deger = bool(v)
    elif tip == "DateTime":
        try:
            deger = fhir_tarih(int(v))
        except (OverflowError, ValueError) as e:
            raise TemsilEdilemez(f"DateTime FHIR aralığı dışı: {v}") from e
    else:
        raise TemsilEdilemez(f"tip desteklenmiyor: {tip}")
    if alan == "valueQuantity":
        return {alan: {"value": deger}}
    return {alan: deger}


def bundle_uret(atama: dict, esleme: dict, onek: str = "Girdi.") -> dict:
    """Atamadan FHIR R4 transaction Bundle'ı. Atamada olmayan tanım kısıtsızdır ve null sayılır."""
    ks, hasta = esleme["kod_sistemi"], esleme["hasta_id"]
    kaynaklar = [{"resourceType": "Patient", "id": hasta}]
    for ad, e in esleme["tanimlar"].items():
        anahtar = onek + ad
        v = atama.get(anahtar)
        if e.get("varlik"):
            if v is None and anahtar in atama:
                raise TemsilEdilemez(f"{ad}: varlık sorgusu null olamaz")
            if not v:
                continue
            deger = {}
        else:
            if v is None:
                continue
            deger = _deger_ogesi(e["tip"], e["alan"], v)
        kaynaklar.append({"resourceType": e["kaynak"], "id": re.sub(r"[^A-Za-z0-9.-]", "-", ad.lower()),
                          **ZORUNLU.get(e["kaynak"], {}),
                          "code": {"coding": [{"system": ks, "code": e["kod"]}]},
                          "subject": {"reference": f"Patient/{hasta}"}, **deger})
    return {"resourceType": "Bundle", "type": "transaction",
            "entry": [{"fullUrl": f"{k['resourceType']}/{k['id']}", "resource": k,
                       "request": {"method": "PUT", "url": f"{k['resourceType']}/{k['id']}"}} for k in kaynaklar]}


def veri_katmani(bundlelar: list[dict], esleme: dict) -> list[dict]:
    """Veri kütüphanesinin bütün tanımlarını her Bundle üzerinde cql-execution ile değerlendirir."""
    adlar = list(esleme["tanimlar"])
    vakalar = [{"id": str(i), "kaynaklar": {}, "fhir": b} for i, b in enumerate(bundlelar)]
    out = []
    for r in motoru_calistir(esleme["veri_kutuphanesi"], adlar, vakalar, motor="cql-execution"):
        if r["hata"]:
            out.append({"HATA": r["hata"]})
        else:
            out.append({ad: motor_degeri(r["degerler"].get(ad)) for ad in adlar})
    return out


def beklenen(atama: dict, esleme: dict, onek: str = "Girdi.") -> dict:
    """Bundle'dan geri okunması beklenen değerler (atamada olmayan tanım null; varlık sorgusu yanlış)."""
    return {ad: (bool(atama.get(onek + ad)) if e.get("varlik") else atama.get(onek + ad))
            for ad, e in esleme["tanimlar"].items()}


def gidis_donus(atamalar: list[dict], esleme: dict, onek: str = "Girdi.") -> list[dict]:
    """Her atama için: Bundle üret, veri katmanında geri oku, karşılaştır."""
    sonuc, bundlelar, yerler = [], [], []
    for a in atamalar:
        try:
            bundlelar.append(bundle_uret(a, esleme, onek))
            yerler.append(len(sonuc))
            sonuc.append({"atama": a, "durum": None})
        except TemsilEdilemez as e:
            sonuc.append({"atama": a, "durum": "temsil_edilemez", "neden": str(e)})
    for i, okunan in zip(yerler, veri_katmani(bundlelar, esleme)):
        bek = beklenen(sonuc[i]["atama"], esleme, onek)
        fark = {ad: (bek[ad], okunan.get(ad)) for ad in bek if "HATA" in okunan or not esit(bek[ad], okunan[ad])}
        sonuc[i].update({"durum": "esit" if not fark else "farkli", "fark": fark})
    return sonuc


# ---- uçtan uca yeniden oynatma ----
def fhir_kaynaklari(esleme: dict, kutuphaneler, stub: str = "Girdi") -> dict:
    """Stub kütüphanesini FHIR veri katmanıyla değiştiren kaynak metinleri.

    Veri kütüphanesi stub'ın adı ve sürümüyle yeniden adlandırılır; içe aktaran kütüphanelere
    `using FHIR` ve `context Patient` eklenir. Gerçek yol kütüphanesi bunları zaten içerir ve doğrudan
    veri katmanını içe aktarır; bu dönüşüm yalnız stub'a göre yazılmış oyuncak kütüphaneler içindir.
    """
    stub_baslik = (CQL / f"{stub}.cql").read_text(encoding="utf-8").splitlines()[0]
    veri = (CQL / f"{esleme['veri_kutuphanesi']}.cql").read_text(encoding="utf-8").splitlines()
    kaynaklar = {stub: "\n".join([stub_baslik] + veri[1:])}
    for ad in kutuphaneler:
        satirlar = (CQL / f"{ad}.cql").read_text(encoding="utf-8").splitlines()
        if any(s.startswith("using FHIR") for s in satirlar):
            continue
        ilk_tanim = next(i for i, s in enumerate(satirlar) if re.match(r"(define|context)\b", s))
        satirlar = ([satirlar[0], "using FHIR version '4.0.1'"] + satirlar[1:ilk_tanim]
                    + ["context Patient"] + satirlar[ilk_tanim:])
        kaynaklar[ad] = "\n".join(satirlar)
    return kaynaklar


def yeniden_oynat_fhir(sonuc, kutuphane: str, tanim: str, esleme: dict, kutuphaneler, onek: str = "Girdi.") -> dict:
    """Karşı örneği FHIR Bundle'ına çevirip özelliği Bundle üzerinde değerlendirir.

    Sınıflar: "gercek" (motor da ihlal ediyor), "motorda_yok" (motor özelliği sağlıyor),
    "temsil_edilemez" (atama bu veri katmanıyla gerçekleşemiyor; karşı örnek sahte), "veri_farki"
    (veri katmanı karşı örnekteki değerleri geri vermiyor; eşleme ya da veri katmanı hatası).
    """
    if sonuc.kanitlandi:
        return {"sinif": None}
    gd = gidis_donus([sonuc.karsi_ornek], esleme, onek)[0]
    if gd["durum"] != "esit":
        return {"sinif": "temsil_edilemez" if gd["durum"] == "temsil_edilemez" else "veri_farki", **gd}
    bundle = bundle_uret(sonuc.karsi_ornek, esleme, onek)
    vaka = {"id": "ko", "kaynaklar": fhir_kaynaklari(esleme, kutuphaneler), "fhir": bundle}
    r = motoru_calistir(kutuphane, [tanim], [vaka], motor="cql-execution")[0]
    mj = r["degerler"].get(tanim) if not r["hata"] else {"t": "HATA", "v": r["hata"]}
    ihlal = mj is None or mj.get("t") == "HATA" or (mj.get("t") == "Boolean" and mj.get("v") is False)
    return {"sinif": "gercek" if ihlal else "motorda_yok", "motor": mj, "bundle": bundle}


# ---- sınama: rastgele atamalarla gidiş-dönüş ----
def rastgele_atama(rng: random.Random, esleme: dict) -> dict:
    """Uç değerler ve null içeren rastgele atama. Varlık sorgularına null verilmez (temsil edilemez)."""
    uclar = {"Integer": [INT_MIN, INT_MAX, 0, -1, 1],
             "DateTime": [0, -62135596800000, 253402300799999, 1, -1]}  # 0001-01-01 ve 9999-12-31 sınırları

    def deger(ad, tip):
        if tip == "Boolean" and esleme["tanimlar"].get(ad, {}).get("varlik"):
            return rng.random() < 0.5
        if rng.random() < 0.25:
            return None
        if tip == "Integer":
            return rng.choice(uclar[tip]) if rng.random() < 0.3 else rng.randint(-1000, 1000)
        if tip == "Boolean":
            return rng.random() < 0.5
        if tip == "Decimal":
            return Fraction(rng.randint(-10 ** 12, 10 ** 12), 10 ** rng.randint(0, 8))
        if tip == "DateTime":
            return rng.choice(uclar[tip]) if rng.random() < 0.3 else rng.randint(-10 ** 12, 4 * 10 ** 12)
        raise ValueError(tip)

    return {f"Girdi.{ad}": deger(ad, tip) for ad, tip in GIRDI.items()}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--vaka", type=int, default=300)
    ap.add_argument("--tohum", type=int, default=7)
    ap.add_argument("--bundle-dizini", default=None, help="üretilen Bundle'ları buraya yaz (sunucuda oynatmak için)")
    a = ap.parse_args()
    esleme = esleme_oku()
    rng = random.Random(a.tohum)
    atamalar = [rastgele_atama(rng, esleme) for _ in range(a.vaka)]
    # Bilerek temsil edilemeyen üç atama: varlık sorgusuna null, 8 haneden ince ve 15 haneden uzun Decimal.
    atamalar += [{**atamalar[0], "Girdi.B2": None}, {**atamalar[0], "Girdi.R": Fraction(1, 3)},
                 {**atamalar[0], "Girdi.R": Fraction(10 ** 16 + 1, 10 ** 8)}]
    sonuc = gidis_donus(atamalar, esleme)
    say = {}
    for s in sonuc:
        say[s["durum"]] = say.get(s["durum"], 0) + 1
    print(f"Gidiş-dönüş ({len(atamalar)} atama, VeriFhir, cql-execution + cql-exec-fhir): {say}")
    for s in sonuc:
        if s["durum"] == "farkli":
            print(f"  FARK {s['fark']}  atama={s['atama']}")
        elif s["durum"] == "temsil_edilemez":
            print(f"  temsil edilemez: {s['neden']}")
    if a.bundle_dizini:
        d = Path(a.bundle_dizini)
        d.mkdir(parents=True, exist_ok=True)
        for i, s in enumerate(sonuc):
            if s["durum"] == "esit":
                (d / f"bundle_{i:04d}.json").write_text(json.dumps(bundle_uret(s["atama"], esleme), indent=1),
                                                         encoding="utf-8")
    tutarsiz = uctan_uca(esleme)
    if say.get("farkli") or tutarsiz:
        sys.exit(1)


def uctan_uca(esleme: dict) -> int:
    """OpOzellik karşı örneklerini aynı motorda (cql-execution) iki yoldan yeniden oynatır: stub Girdi ile ve
    FHIR Bundle + VeriFhir ile. Veri katmanı değerleri koruyorsa iki yolun sınıfı ve değeri aynı olmalı."""
    import shutil

    from ceviri_dogrulama import stub_girdi
    from elm2smt import Cevirici
    from kanit import KLINIK_ZAMAN, kanitla, yeniden_oynat
    from ornek_kanit import elm_uret

    def motor(k, adlar, vakalar):
        return motoru_calistir(k, adlar, vakalar, motor="cql-execution")

    print("Uçtan uca yeniden oynatma (OpOzellik, uyum spec; cql-execution: stub Girdi ile FHIR Bundle):")
    elm = elm_uret()
    tutarsiz = 0
    try:
        cv = Cevirici(elm, "OpOzellik", uyum="spec", zaman_araligi=KLINIK_ZAMAN)
        for q in ("Q1_PencereNullGuvenli", "Q2_KorumaliNullGuvenli", "Q3_HatasizAralik"):
            s = kanitla(cv, q)
            if s.kanitlandi:
                print(f"  {q}: kanıtlandı")
                continue
            st = yeniden_oynat(s, "OpOzellik", q, cv, lambda at: {"Girdi": stub_girdi(at)}, motor)
            fh = yeniden_oynat_fhir(s, "OpOzellik", q, esleme, ("OpT0", "OpT1", "OpOzellik"))
            ayni = st["sinif"] == fh["sinif"] and (st.get("motor") or {}).get("t") == (fh.get("motor") or {}).get("t") \
                and (st.get("motor") or {}).get("v") == (fh.get("motor") or {}).get("v")
            tutarsiz += not ayni
            kaynak = [e["resource"]["resourceType"] + "/" + e["resource"]["id"] for e in fh.get("bundle", {}).get("entry", [])]
            print(f"  {q}: neden={s.neden} karşı örnek={s.karsi_ornek}\n"
                  f"      stub: {st['sinif']} {st.get('motor')} | FHIR: {fh['sinif']} {fh.get('motor')} "
                  f"| Bundle: {kaynak} | {'AYNI' if ayni else 'TUTARSIZ'}")
    finally:
        shutil.rmtree(elm, ignore_errors=True)
    return tutarsiz


if __name__ == "__main__":
    main()
