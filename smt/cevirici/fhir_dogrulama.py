"""FHIR tip soyutlamasının çeviri doğrulaması: Z3 değerleri ile FHIR verisi üzerinde motor sonuçları.

Test kütüphanesi `OpFhir` (testler/cql/OpFhir.cql) FHIR R4 alanlarına doğrudan erişir: ilkel alanlar ve örtük
FHIRHelpers dönüşümleri, iç içe sınıflar, liste alanları, seçim tipleri (As/Is), ToCode, null yayılımı.
Retrieve tanımları serbest değişkenle soyutlanır; öteki tanımların terimleri bu serbest değişkenler üzerindedir.

Her vektör bütün serbest değişkenlere değer atar. Atama, değişken adlarındaki yollara göre bir FHIR R4 Bundle'a
çevrilir:
- `<kök>#n`: Retrieve sonucundaki kaynak sayısı; `<yol>.<alan>#n`: liste alanının eleman sayısı (0: alan yok);
- `<yol>.<alan>#var`: sınıf ya da seçim tipli alan var mı;
- `<yol>.<alan>#tip`: seçim tipinde seçilen seçenek; seçenek değeri `<yol>.<alan>:<tip>` (JSON'da `valueInteger`);
- öteki adlar ilkel alan değerleridir (null: alan yok).
Bundle cql-execution + cql-exec-fhir ile değerlendirilir; her tanımın motor değeri, çevirinin aynı atamadaki
değeriyle (ve çalışma zamanı hatası koşuluyla) karşılaştırılır.

Vektörler: rastgele atamalar ve her tanımın her davranışı (null, doğru/yanlış, hata...) için çözücü modelleri.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/fhir_dogrulama.py [--rastgele 300] [--json DOSYA] [--sifir-bekle]
FHIRHelpers 4.0.1 kaynağı `--fhirhelpers` ile verilmezse sabit bir commit'ten indirilir ve SHA-256 ile denetlenir.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from fractions import Fraction
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceviri_dogrulama import ARAC, CQL, esit, motor_degeri, motor_surumu, motoru_calistir  # noqa: E402
from elm2smt import (AltKumeDisi, Cevirici, FhirSinif, _python, _somut_bool, _varsayilan,  # noqa: E402
                     belirtec_yapi, dize_py, dize_val)
from fhir_bundle import EPOCH, INT_MAX, INT_MIN, TemsilEdilemez, fhir_ondalik, fhir_tarih  # noqa: E402
from fhir_model import varsayilan as model_bilgisi  # noqa: E402

KUTUPHANE = "OpFhir"
# Bilinçli olumsuz testler: çevirici bunları kabul etmemeli (sessiz yaklaşıklama olmadığını sınar).
BEKLENEN_DISI = {"F35 Sinif Denkligi", "F46 Deger Age Mi"}
HASTA = "p1"
FHIRHELPERS_URL = ("https://raw.githubusercontent.com/cqframework/clinical_quality_language/"
                   "e31ffe807f4cf074f067eef031727e282b8677c8/quick/src/main/resources/org/hl7/fhir/FHIRHelpers-4.0.1.cql")
FHIRHELPERS_SHA256 = "6748661c16fe66dd07a68f07f77f7fea44e8b933d265dcc3c575964ba8329591"
ONBELLEK = Path(__file__).resolve().parent.parent / ".onbellek"

T0 = int((dt.datetime(2024, 1, 1) - EPOCH).total_seconds() * 1000)
GUN = 86_400_000
KOD_SISTEMI = "http://example.org/elm2smt"
ADAY_DIZE = {
    "system": [KOD_SISTEMI, "http://example.org/baska"],
    "code": ["x", "y", "z", "active"],
    "status": ["final", "amended", "preliminary", "finished", "cancelled"],
    "text": ["metin", "a", ""],
    "": ["a", "x", "", "final"],
}
ADAY_INT = [-1, 0, 3, 5, 6, 10]
ADAY_DT = [T0 - GUN, T0 - 1, T0, T0 + 1, T0 + GUN]
D0 = T0 // GUN  # 2024-01-01 (gün sayısı)
ADAY_TARIH = [D0 - 366, D0 - 1, D0, D0 + 1, D0 + 30, D0 + 59, D0 + 731]  # 59: 2024-02-29; 30: 31 Ocak
ADAY_DEC = [Fraction(0), Fraction(3, 2), Fraction(-9, 4)]
DOKUNULMAYAN = {"Time": "12:00:00", "Date": "2024-01-01"}


# ---- FHIRHelpers kaynağı ----
def fhirhelpers_kaynagi(yol: str | None) -> str:
    if yol:
        return Path(yol).read_text(encoding="utf-8")
    hedef = ONBELLEK / "FHIRHelpers-4.0.1.cql"
    if not hedef.exists():
        ONBELLEK.mkdir(exist_ok=True)
        istek = urllib.request.Request(FHIRHELPERS_URL, headers={"User-Agent": "elm2smt-test"})
        with urllib.request.urlopen(istek, timeout=60) as yanit:  # noqa: S310 — sabit https adresi
            veri = yanit.read()
        if hashlib.sha256(veri).hexdigest() != FHIRHELPERS_SHA256:
            raise RuntimeError("FHIRHelpers-4.0.1.cql: SHA-256 tutmuyor")
        hedef.write_bytes(veri)
    veri = hedef.read_bytes()
    if hashlib.sha256(veri).hexdigest() != FHIRHELPERS_SHA256:
        raise RuntimeError(f"{hedef}: SHA-256 tutmuyor")
    return veri.decode("utf-8")


# ---- değişken alanları ----
def _son_alan(ad: str) -> str:
    m = re.search(r"\.([A-Za-z_][A-Za-z0-9_]*)$", ad)
    return m.group(1) if m else ""


def _tip_sayisi(cv: Cevirici, x) -> int:
    """Seçici değişkenin alabileceği değer sayısı (kısıtlardan)."""
    s = z3.Solver()
    s.add(*cv.kisitlar)
    n = 0
    while n < 64:
        s.push()
        s.add(x.v == n)
        if s.check() != z3.sat:
            s.pop()
            return n
        s.pop()
        n += 1
    raise RuntimeError("seçici sınırı bulunamadı")


def dokunulan_secenekler(cv: Cevirici) -> dict:
    """Seçici değişkeni -> çevirinin okuduğu seçeneklerin indeksleri (As ile açılanlar)."""
    out = {}
    for ad in cv.serbest:
        if ad.endswith("#tip"):
            d = cv._yapi_bellek.get(ad[:-len("#tip")])
            out[ad] = sorted(d.v._bellek) if d is not None and d.tip == "Choice" else []
    return out


def rastgele_atama(cv: Cevirici, rng: random.Random, tip_sayilari: dict, tercih: dict | None = None) -> dict:
    """Rastgele atama. Seçicide, çevirinin okuduğu seçenekler 0,7 olasılıkla tercih edilir (11 seçenekli
    value[x]'te mantığın baktığı seçenek eşit olasılıkla nadiren gelir)."""
    a = {}
    for ad, x in cv.serbest.items():
        if ad.endswith("#n"):
            a[ad] = rng.randint(0, cv.k)
        elif ad.endswith("#var"):
            a[ad] = rng.random() < 0.75
        elif ad.endswith("#tip"):
            secilen = (tercih or {}).get(ad) or []
            a[ad] = rng.choice(secilen) if secilen and rng.random() < 0.7 else rng.randrange(tip_sayilari[ad])
        elif not z3.is_false(x.nul) and rng.random() < 0.25:
            a[ad] = None
        elif x.tip == "String":
            a[ad] = rng.choice(ADAY_DIZE.get(_son_alan(ad), ADAY_DIZE[""]))
        elif x.tip == "Integer":
            a[ad] = rng.choice(ADAY_INT)
        elif x.tip == "Boolean":
            a[ad] = rng.random() < 0.5
        elif x.tip == "DateTime":
            a[ad] = rng.choice(ADAY_DT)
        elif x.tip == "Date":
            a[ad] = rng.choice(ADAY_TARIH)
        elif x.tip == "Decimal":
            a[ad] = rng.choice(ADAY_DEC)
        else:
            raise RuntimeError(f"bilinmeyen değişken tipi: {ad}: {x.tip}")
    return a


def _alan_kisitlari(cv: Cevirici, adlar):
    """Çözücü modellerinin FHIR JSON'da temsil edilebilmesi için değer aralıkları (yalnız verilen değişkenler)."""
    # Dizelere düzenli ifade kısıtı konmaz (Z3 dize çözücüsünde zaman aşımına yol açıyor); kontrol karakteri
    # içeren model değeri Bundle üretiminde temsil edilemez sayılır.
    out = list(cv.kisitlar)
    for ad in adlar:
        x = cv.serbest[ad]
        if x.tip == "String":
            out += [z3.Length(x.v) <= 30]
        elif x.tip == "Integer":
            out += [x.v >= -20, x.v <= 20]
        elif x.tip == "DateTime":
            out += [x.v >= T0 - 10 * GUN, x.v <= T0 + 10 * GUN]
        elif x.tip == "Date":
            out += [x.v >= D0 - 800, x.v <= D0 + 800]
        elif x.tip == "Decimal":
            out += [z3.IsInt(x.v * 100), x.v >= -100, x.v <= 100]
    return out


def _model_atamasi(m, cv: Cevirici, adlar, doldur: dict) -> dict:
    a = dict(doldur)  # hedefte geçmeyen değişkenler rastgele
    for ad in adlar:
        x = cv.serbest[ad]
        if z3.is_true(m.eval(x.nul, model_completion=True)):
            a[ad] = None
            continue
        v = m.eval(x.v, model_completion=True)
        a[ad] = (dize_py(v) if x.tip == "String" else z3.is_true(v) if x.tip == "Boolean"
                 else v.as_long() if x.tip in ("Integer", "DateTime", "Date")
                 else Fraction(v.numerator_as_long(), v.denominator_as_long()))
    return a


def _gecen_adlar(cv: Cevirici, terimler) -> list[str]:
    """Terimlerde geçen serbest değişkenlerin adları."""
    sabitler, gorulen, yigin = set(), set(), list(terimler)
    while yigin:  # paylaşılan alt terimler bir kez gezilir (z3util.get_vars DAG'de üstel sürüyor)
        t = yigin.pop()
        if t.get_id() in gorulen:
            continue
        gorulen.add(t.get_id())
        if z3.is_const(t) and t.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            sabitler.add(str(t))
        else:
            yigin.extend(t.children())
    return [ad for ad, x in cv.serbest.items()
            if str(x.v) in sabitler or (not z3.is_false(x.nul) and str(x.nul) in sabitler)]


def cozucu_atamalari(cv: Cevirici, d, hata, rng: random.Random, tip_sayilari: dict, tercih: dict,
                     n_her: int = 2) -> list[dict]:
    hedefler = [d.nul, z3.Not(d.nul), hata, z3.Not(hata)]
    if d.tip == "Boolean":
        hedefler += [z3.And(z3.Not(d.nul), d.v), z3.And(z3.Not(d.nul), z3.Not(d.v))]
    elif d.tip == "Integer":
        hedefler += [z3.And(z3.Not(d.nul), d.v == 0), z3.And(z3.Not(d.nul), d.v >= 2)]
    terim = [d.nul, d.v, hata] if isinstance(d.v, z3.ExprRef) else [d.nul, hata]
    adlar = _gecen_adlar(cv, terim + list(cv.kisitlar))
    taban = _alan_kisitlari(cv, adlar)
    out = []
    for h in hedefler:
        s = z3.Solver()
        s.set("random_seed", rng.randint(0, 10_000))
        s.set("timeout", 10_000)
        s.add(*taban)
        s.add(h)
        for _ in range(n_her):
            if s.check() != z3.sat:
                break
            m = s.model()
            out.append(_model_atamasi(m, cv, adlar, rastgele_atama(cv, rng, tip_sayilari, tercih)))
            xs = [cv.serbest[ad] for ad in adlar]
            farkli = [x.nul != m.eval(x.nul, model_completion=True) for x in xs]
            farkli += [x.v != m.eval(x.v, model_completion=True) for x in xs]
            s.add(z3.Or(farkli))
    return out


# ---- atama -> FHIR Bundle ----
def _json_deger(tip: str, v):
    if tip == "String":
        if any(ord(c) < 32 and c not in "\t\r\n" for c in v):
            raise TemsilEdilemez("dizede kontrol karakteri (FHIR string'de yasak)")
        return v
    if tip == "Boolean":
        return bool(v)
    if tip == "Integer":
        if not INT_MIN <= int(v) <= INT_MAX:
            raise TemsilEdilemez(f"Integer aralık dışı: {v}")
        return int(v)
    if tip == "Decimal":
        return fhir_ondalik(v)
    if tip == "DateTime":
        return fhir_tarih(int(v))
    if tip == "Date":
        return dt.date.fromordinal(int(v) + dt.date(1970, 1, 1).toordinal()).isoformat()
    raise TemsilEdilemez(f"tip desteklenmiyor: {tip}")


def _varsayilan_ilkel(tip: str):
    return {"String": "a", "Boolean": False, "Integer": 0, "Decimal": Fraction(0), "DateTime": T0, "Date": D0}[tip]


def _alanlar(atama: dict, onek: str) -> list[str]:
    """Atamada `onek.<alan>...` biçiminde geçen alan adları (ilk görülme sırasıyla)."""
    out = []
    for ad in atama:
        if ad.startswith(onek + "."):
            m = re.match(r"[A-Za-z_][A-Za-z0-9_]*", ad[len(onek) + 1:])
            if m and m.group(0) not in out:
                out.append(m.group(0))
    return out


def _deger(atama: dict, ad: str, yapi):
    if isinstance(yapi, str):
        v = atama.get(ad)
        if v is None and yapi in DOKUNULMAYAN:
            return DOKUNULMAYAN[yapi]  # çevirinin hiç okumadığı seçenek (ör. valueTime): yalnız seçimi belirler
        return _json_deger(yapi, _varsayilan_ilkel(yapi) if v is None else v)
    if isinstance(yapi, tuple) and yapi[0] == "Tuple" and isinstance(yapi[1], FhirSinif):
        return nesne(atama, ad, yapi[1].ad)
    raise TemsilEdilemez(f"iç değer: {ad}: {yapi}")


def nesne(atama: dict, onek: str, sinif: str) -> dict:
    mi = model_bilgisi()
    j = {}
    for alan in _alanlar(atama, onek):
        b = mi.alanlar(sinif).get(alan)
        if b is None:
            raise TemsilEdilemez(f"FHIR alanı yok: {sinif}.{alan}")
        yapi, a = belirtec_yapi(b), f"{onek}.{alan}"
        if isinstance(yapi, str):
            if atama.get(a) is not None:
                j[alan] = _json_deger(yapi, atama[a])
        elif yapi[0] == "List":
            n = atama.get(a + "#n") or 0
            if n:
                j[alan] = [_deger(atama, f"{a}[{i}]", yapi[1]) for i in range(n)]
        elif yapi[0] == "Tuple":
            if atama.get(a + "#var"):
                j[alan] = nesne(atama, a, yapi[1].ad)
        elif yapi[0] == "Choice":
            if atama.get(a + "#var"):
                tam, y = yapi[1][atama[a + "#tip"]]
                kisa = tam.split(".", 1)[1]
                j[alan + kisa[0].upper() + kisa[1:]] = _deger(atama, f"{a}:{kisa}", y)
        else:
            raise TemsilEdilemez(f"alan yapısı: {a}: {yapi}")
    return j


# Hasta başvurusu çoğu kaynakta `subject`, bazılarında `patient` alanındadır (cql-exec-fhir kaynakları tipe göre
# seçer; alan yalnız FHIR geçerliliği için).
HASTA_ALANI = {"Immunization": "patient"}


def bundle_kur(atama: dict, kokler: dict) -> dict:
    kaynaklar = [{"resourceType": "Patient", "id": HASTA}]
    for kok, sinif in kokler.items():
        tur = sinif.split(".", 1)[1]
        for i in range(atama.get(kok + "#n") or 0):
            j = nesne(atama, f"{kok}[{i}]", sinif)
            kaynaklar.append({"resourceType": tur, "id": f"{tur.lower()}-{i}", **j,
                              HASTA_ALANI.get(tur, "subject"): {"reference": f"Patient/{HASTA}"}})
    return {"resourceType": "Bundle", "type": "collection",
            "entry": [{"fullUrl": f"{k['resourceType']}/{k['id']}", "resource": k} for k in kaynaklar]}


# ---- somutlaştırma ----
def ikame(atama: dict, serbest: dict) -> list:
    alt = []
    for ad, s in serbest.items():
        val = atama.get(ad)
        if not (z3.is_true(s.nul) or z3.is_false(s.nul)):
            alt.append((s.nul, z3.BoolVal(val is None)))
        if val is None:
            alt.append((s.v, _varsayilan(s.tip)))
        elif s.tip == "Boolean":
            alt.append((s.v, z3.BoolVal(bool(val))))
        elif s.tip in ("Integer", "DateTime", "Date"):
            alt.append((s.v, z3.IntVal(int(val))))
        elif s.tip == "Decimal":
            alt.append((s.v, z3.RealVal(str(Fraction(val)))))
        elif s.tip == "String":
            alt.append((s.v, dize_val(val)))
    return alt


# ---- doğrulama ----
def dogrula(tohum: int, n_rastgele: int, fhirhelpers: str | None):
    rng = random.Random(tohum)
    fh = fhirhelpers_kaynagi(fhirhelpers)
    gecici = Path(tempfile.mkdtemp(prefix="fhir_dogrulama_"))
    try:
        (gecici / "cql").mkdir()
        shutil.copy(CQL / f"{KUTUPHANE}.cql", gecici / "cql" / f"{KUTUPHANE}.cql")
        (gecici / "cql" / "FHIRHelpers.cql").write_text(fh, encoding="utf-8")
        p = subprocess.run(["node", str(ARAC), "cevir", "--dir", str(gecici / "cql"), "--out", str(gecici / "elm"),
                            "FHIRHelpers", KUTUPHANE], capture_output=True, text=True, encoding="utf-8",
                           cwd=ARAC.parent)
        if p.returncode != 0 or not (gecici / "elm" / f"{KUTUPHANE}.json").exists():
            raise RuntimeError(p.stdout[-2000:] + p.stderr[-2000:])
        return _dogrula(gecici / "elm", rng, n_rastgele, fh)
    finally:
        shutil.rmtree(gecici, ignore_errors=True)


def _dogrula(elm_dizini: Path, rng, n_rastgele, fh):
    cv = Cevirici(elm_dizini, KUTUPHANE, soyut=())
    terimler, disi, kokler = {}, {}, {}
    for ad in cv.tanimlar():
        if ad == "Patient":
            continue
        try:
            d = cv.tanim(ad)
        except AltKumeDisi as e:
            disi[ad] = str(e)
            continue
        if d.tip == "List" and any(u.startswith(f"{KUTUPHANE}.{ad}: veri erişimi") for u in cv.uyarilar):
            el = d.v[0][1] if d.v else None
            if el is None or not isinstance(el.v, dict) or not hasattr(el.v, "sinif"):
                raise RuntimeError(f"Retrieve tanımı FHIR sınıf listesi değil: {ad}")
            kokler[f"{KUTUPHANE}.{ad}"] = el.v.sinif
            continue
        soyut = [u for u in cv.uyarilar if u.startswith(f"{KUTUPHANE}.{ad}: sorgu çevrilemedi")]
        if soyut:
            # Çevrilemeyen sorgu içeren tanım serbest değişkene soyutlanır (aşırı yaklaşıklama); değeri
            # motorla karşılaştırılamaz, alt küme dışı sayılır.
            disi[ad] = soyut[0].split(": ", 1)[1]
            continue
        terimler[ad] = (d, cv.hata_kosulu(ad))
    tip_sayilari = {ad: _tip_sayisi(cv, x) for ad, x in cv.serbest.items() if ad.endswith("#tip")}

    tercih = dokunulan_secenekler(cv)
    atamalar = [rastgele_atama(cv, rng, tip_sayilari, tercih) for _ in range(n_rastgele)]
    for ad, (d, hata) in terimler.items():
        atamalar += cozucu_atamalari(cv, d, hata, rng, tip_sayilari, tercih)

    vakalar, gecerli, temsil_edilemez = [], [], []
    gorulen = set()
    for a in atamalar:
        try:
            b = bundle_kur(a, kokler)
        except TemsilEdilemez as e:
            temsil_edilemez.append(str(e))
            continue
        k = json.dumps(b, sort_keys=True)
        if k in gorulen:
            continue
        gorulen.add(k)
        vakalar.append({"id": str(len(vakalar)), "kaynaklar": {"FHIRHelpers": fh}, "fhir": b})
        gecerli.append(a)

    ifadeler = list(terimler)
    sonuc = motoru_calistir(KUTUPHANE, ifadeler, vakalar, motor="cql-execution")
    rapor = {ad: {"vektor": 0, "uyusmazlik": 0, "dagilim": {}, "ornekler": []} for ad in ifadeler}
    degerler = {ad: set() for ad in ifadeler}
    motor_hatalari = []
    for a, vaka, r in zip(gecerli, vakalar, sonuc):
        if r["hata"]:
            motor_hatalari.append({"bundle": vaka["fhir"], "hata": r["hata"]})
            continue
        alt = ikame(a, cv.serbest)
        for ad in ifadeler:
            d, hata = terimler[ad]
            rapor[ad]["vektor"] += 1
            mj = r["degerler"].get(ad)
            z_hata = _somut_bool(hata, alt) if not z3.is_false(hata) else False
            m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
            if z_hata or m_hata:
                ok, z, m = z_hata == m_hata, "HATA" if z_hata else "değer", "HATA" if m_hata else motor_degeri(mj)
            else:
                z, m = _python(d, alt), motor_degeri(mj)
                ok = esit(z, m)
            sinif = ("HATA" if z == "HATA" else "null" if z is None else str(z) if isinstance(z, bool)
                     else "değer")
            rapor[ad]["dagilim"][sinif] = rapor[ad]["dagilim"].get(sinif, 0) + 1
            if sinif == "değer":
                degerler[ad].add(repr(z))
            if not ok:
                rapor[ad]["uyusmazlik"] += 1
                if len(rapor[ad]["ornekler"]) < 5:
                    rapor[ad]["ornekler"].append({"z3": repr(z), "motor": repr(m), "bundle": vaka["fhir"]})
    for ad in ifadeler:
        rapor[ad]["farkli_deger"] = len(degerler[ad])
    return {"kutuphane": KUTUPHANE, "motor": "cql-execution", "motor_surumu": motor_surumu("cql-execution"),
            "vaka_sayisi": len(vakalar), "temsil_edilemez": len(temsil_edilemez), "kokler": kokler,
            "serbest_degisken": len(cv.serbest), "tanimlar": rapor, "alt_kume_disi": disi,
            "motor_hata_sayisi": len(motor_hatalari), "motor_hatalari": motor_hatalari[:3]}


def ozet(r) -> str:
    uy = sum(t["uyusmazlik"] for t in r["tanimlar"].values())
    kars = sum(t["vektor"] for t in r["tanimlar"].values())
    satirlar = [f"{r['kutuphane']} | motor {r['motor']} {r['motor_surumu']} | vaka {r['vaka_sayisi']} | "
                f"tanım {len(r['tanimlar'])} | karşılaştırma {kars} | uyuşmazlık {uy} | "
                f"alt küme dışı {len(r['alt_kume_disi'])} | temsil edilemez {r['temsil_edilemez']} | "
                f"motor hatası {r['motor_hata_sayisi']} | serbest değişken {r['serbest_degisken']}"]
    tek = [ad for ad, t in r["tanimlar"].items() if len(t["dagilim"]) + max(t["farkli_deger"] - 1, 0) < 2]
    if tek:
        satirlar.append(f"  tek davranış gözlenen tanımlar: {', '.join(tek)}")
    for ad, t in r["tanimlar"].items():
        if t["uyusmazlik"]:
            satirlar.append(f"  {ad}: {t['uyusmazlik']}/{t['vektor']} uyuşmazlık; örnek z3={t['ornekler'][0]['z3']} "
                            f"motor={t['ornekler'][0]['motor']}")
    for ad, neden in r["alt_kume_disi"].items():
        satirlar.append(f"  alt küme dışı: {ad}: {neden}")
    return "\n".join(satirlar)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--tohum", type=int, default=7)
    ap.add_argument("--rastgele", type=int, default=300)
    ap.add_argument("--fhirhelpers", help="FHIRHelpers-4.0.1.cql yolu (verilmezse indirilir ve denetlenir)")
    ap.add_argument("--json", help="ayrıntılı sonuç dosyası")
    ap.add_argument("--sifir-bekle", action="store_true",
                    help="uyuşmazlık, beklenmeyen alt küme sınıflaması ya da motor hatası varsa çıkış kodu 1")
    a = ap.parse_args()
    r = dogrula(a.tohum, a.rastgele, a.fhirhelpers)
    print(ozet(r))
    if a.json:
        Path(a.json).write_text(json.dumps(r, ensure_ascii=False, indent=1, default=str), encoding="utf-8")
    beklenmeyen = set(r["alt_kume_disi"]) ^ BEKLENEN_DISI  # beklenmeyen ret ya da beklenen retin kaybolması
    if beklenmeyen:
        print(f"  beklenmeyen alt küme sınıflaması: {sorted(beklenmeyen)}")
    hatali = (sum(t["uyusmazlik"] for t in r["tanimlar"].values()) or beklenmeyen or r["motor_hata_sayisi"])
    return 1 if a.sifir_bekle and hatali else 0


if __name__ == "__main__":
    sys.exit(main())
