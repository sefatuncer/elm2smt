"""Girdi kaynağı ablasyonu, tarih kütüphanesi (OpT5, girdi_ablasyonu_t5.py) dışındaki test kütüphaneleri.

Soru (girdi_ablasyonu_t5.py ile aynı): ayrışmaları hangi girdi kaynağı tetikliyor? Her kütüphanede kendi düzeneğinin
kaynakları aynen kullanılır; yalnız her vektör kaynağıyla etiketlenir:
  sinir          tanımın sabitleri ve komşuları, null ve tipin aday değerlerinin kartezyen çarpımı (tanım başına
                 kütüphanenin kendi sınırı: OpT0–OpT2 400, OpT4 500). OpT3'ün düzeneğinde bu kaynak yok.
  cozucu         Z3 modelleri (null / doğru / yanlış / hata hedefleri; kütüphanenin kendi değer kısıtlarıyla)
  aday_rastgele  kütüphanenin aday havuzundan rastgele (raporlanan koşulardaki rastgele vektörler)
  saf_gercekci   saf rastgele, gerçekçi aralık: Integer [-100, 100], Decimal [-100, 100] üç ondalık,
                 DateTime 1900–2100, dize 0–8 basılabilir ASCII karakter
  saf_tam        saf rastgele, tipin tam aralığı: Integer 32 bit, Decimal 20 tam ve 8 ondalık hane,
                 DateTime 0001–9999, dize 0–8 Unicode skaler değeri (vekiller ve C0/C1 denetim karakterleri hariç)
Null olasılığı 0,1 (değerlendirme zamanı parametresi hariç). Kod (OpT3): sistem iki test sisteminden biri, kod a–z.
Tanımlar ve hedefli vektörler, karşılaştırma ve desen sınıflaması raporlanan koşulardaki modüllerden gelir:
  OpT0, OpT1, OpT2  ceviri_dogrulama (t01) + js_desen_t012.sinifla_uret
  OpT0b             aynı yol + decimal_temsil.sinifla
  OpT3              ceviri_dogrulama_t23 + siniflandir_t23.desenler (değer kümesi tanımları cqf-js'te yok)
  OpT4              ceviri_dogrulama_t4 (UF içeren tanımlarda tutarlılık denetimi) + t4.desen
Desene bağlanmayan sapma "aciklanamayan" sayılır ve örnekleriyle yazılır. Pilot koşu (tohum 99, --pilot) yalnız
raporlanan koşuların desenleriyle yapıldı; tam aralıkta çıkan sapmalar için aralik_desen.py desenleri pilottan sonra,
yoklama ve kaynak okumasıyla yazıldı ve ana koşularda (tohum 5, 11–14) değiştirilmedi.

Decimal girdileri metne kesin biçimle yazılır (_ondalik): modüllerdeki float biçimi raporlanan koşuların aralığında
aynı metni verir, ama 20 tam haneli değerlerde hassasiyet kaybettirir.

Atama ve bütçe: hedefli vektörler (sınır, çözücü) yalnız hedef tanımlarının sonucunda o kaynağa yazılır; rastgele
vektörler her tanımda sayılır. Serbest değişkeni olmayan tanımlar "sabit_test" sayılır (girdiden bağımsız).

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/girdi_ablasyonu.py --kutuphane OpT1 --tohum 5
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
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

BURASI = Path(__file__).resolve().parent
SMT = BURASI.parents[1] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
sys.path.insert(0, str(BURASI))
import ceviri_dogrulama as t01  # noqa: E402
import ceviri_dogrulama_t23 as t23  # noqa: E402
import ceviri_dogrulama_t4 as t4  # noqa: E402
import siniflandir_t23  # noqa: E402
import decimal_temsil  # noqa: E402
import js_desen_t012  # noqa: E402
import aralik_desen  # noqa: E402
from elm2smt import EPOCH, AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402
import datetime as dt  # noqa: E402
import z3  # noqa: E402

KAYNAKLAR = ["sinir", "cozucu", "aday_rastgele", "saf_gercekci", "saf_tam"]
SABIT = "sabit_test"
MOTORLAR = ["cqf-js", "cql-execution"]
NULL_OLASILIGI = 0.1
ARALIK_DESENLERI = True  # --pilot ile kapanır: pilotta yalnız raporlanan koşuların desenleri


def _ms(y, mo=1, d=1, h=0, mi=0, s=0, ms=0):
    return int((dt.datetime(y, mo, d, h, mi, s, ms * 1000) - EPOCH) / dt.timedelta(milliseconds=1))


ARALIK = {
    "gercekci": {"Integer": (-100, 100), "Decimal": (-100_000, 100_000, 3),
                 "DateTime": (_ms(1900), _ms(2100, 12, 31, 23, 59, 59, 999)), "String": (0x20, 0x7E)},
    "tam": {"Integer": (-2 ** 31, 2 ** 31 - 1), "Decimal": (-(10 ** 28 - 1), 10 ** 28 - 1, 8),
            "DateTime": (_ms(1), _ms(9999, 12, 31, 23, 59, 59, 999)), "String": (0x20, 0x10FFFF)},
}


def _ondalik(val):
    """Fraction -> en çok 8 ondalık haneli kesin CQL Decimal literali (float biçimiyle aynı metin, hassasiyet kaybı
    yok). 8 haneden uzun kesirler yarıya yuvarlanır (raporlanan koşuların aday ve çözücü değerlerinde olmaz)."""
    f = Fraction(val)
    isaret = "-" if f < 0 else ""
    f = abs(f)
    olcek = f * 10 ** 8
    n = olcek.numerator // olcek.denominator
    if (olcek - n) * 2 >= 1:
        n += 1
    tam, kesir = divmod(n, 10 ** 8)
    s = f"{tam}.{kesir:08d}".rstrip("0")
    s = s + "0" if s.endswith(".") else s
    return ("-" if isaret and n else "") + s


def _literal_uret(eski):
    def literal(tip, val):
        if tip == "Decimal" and val is not None:
            return _ondalik(val)
        return eski(tip, val)
    return literal


t01.literal = _literal_uret(t01.literal)
t4.literal = _literal_uret(t4.literal)


def saf_deger(rng, tip, kip):
    a = ARALIK[kip]
    if tip == "Boolean":
        return rng.random() < 0.5
    if tip == "Integer":
        return rng.randint(*a["Integer"])
    if tip == "Decimal":
        lo, hi, hane = a["Decimal"]
        if kip == "tam":  # tam hane sayısı 0–20 eşit olasılıklı (yoksa hemen her değer 10^19 mertebesinde olur)
            tam = rng.randint(0, 10 ** rng.randint(0, 20) - 1)
            return (-1 if rng.random() < 0.5 else 1) * (tam + Fraction(rng.randint(0, 10 ** 8 - 1), 10 ** 8))
        return Fraction(rng.randint(lo, hi), 10 ** hane)
    if tip == "DateTime":
        return rng.randint(*a["DateTime"])
    if tip == "String":
        lo, hi = a["String"]
        s = []
        for _ in range(rng.randint(0, 8)):
            while True:
                k = rng.randint(lo, hi)
                if not (0xD800 <= k <= 0xDFFF or 0x7F <= k <= 0x9F):
                    break
            s.append(chr(k))
        return "".join(s)
    raise ValueError(tip)


def saf_null(rng, tip, kip):
    return None if rng.random() < NULL_OLASILIGI else saf_deger(rng, tip, kip)


# ---------------------------------------------------------------------------------------------------------------
class T01:
    """OpT0, OpT0b, OpT1, OpT2: Girdi stub'ı (+ OpT1'de değerlendirme zamanı parametresi)."""
    girdi = "Girdi"

    def __init__(self, kut):
        self.ad = kut
        self.degiskenler = t01.tum_degiskenler(kut)
        self.ek = None
        self.carpim = 400

    def hazirla(self, elm_dizini, rng):
        self.elm_dizini = elm_dizini
        elm = json.loads((elm_dizini / f"{self.ad}.json").read_text(encoding="utf-8"))["library"]
        terimler, ham = {}, []
        for s in elm["statements"]["def"]:
            ad = s["name"]
            if s.get("type") == "FunctionDef":
                continue
            cv = Cevirici(elm_dizini, self.ad, uyum="spec")
            try:
                d = cv.tanim(ad)
            except AltKumeDisi:
                continue
            hata = cv.hata_kosulu(ad)
            terimler[ad] = (d, cv.serbest, hata)
            sabitler = t01.literaller(s["expression"], set())
            listeler = [[(a, v) for v in t01.adaylar(x.tip, sabitler, rng)] for a, x in cv.serbest.items()]
            carpim = list(itertools.product(*listeler))
            if len(carpim) > self.carpim:
                carpim = rng.sample(carpim, self.carpim)
            ham += [(t01.rastgele_tamamla(dict(c), self.degiskenler, rng), "sinir", ad) for c in carpim]
            ham += [(t01.rastgele_tamamla(v, self.degiskenler, rng), "cozucu", ad)
                    for v in t01.cozucu_vektorleri(d, cv.serbest, rng=rng, hata=hata)]
        self.terimler = terimler
        # Önce raporlanan koşuların desenleri, sonra pilottan sonra eklenen tam aralık desenleri (aralik_desen.py).
        zincir = {m: [js_desen_t012.sinifla_uret(m)] for m in MOTORLAR}
        if self.ad == "OpT0b":
            zincir = {m: [decimal_temsil.sinifla] + z for m, z in zincir.items()}
        if ARALIK_DESENLERI:
            zincir = {m: z + [aralik_desen.sinifla(m)] for m, z in zincir.items()}
        self.sinifla = {m: (lambda fs: (lambda *x: next((d for f in fs if (d := f(*x))), None)))(z)
                        for m, z in zincir.items()}
        return terimler, ham

    def aday_rastgele(self, rng):
        return t01.rastgele_tamamla({}, self.degiskenler, rng)

    def saf(self, rng, kip):
        v = {}
        for ad, tip in self.degiskenler.items():
            v[ad] = saf_deger(rng, tip, kip) if ad.startswith("param.") else saf_null(rng, tip, kip)
        return v

    def anahtar(self, v):
        return tuple(sorted((a, str(x)) for a, x in v.items()))

    def vaka(self, i, v):
        kaynak = {"Girdi": t01.stub_girdi(v)}
        pm = t01.cql_metni_param(self.ad, v)
        if pm:
            kaynak[self.ad] = pm
        return {"id": str(i), "kaynaklar": kaynak}

    def motor_tanimlari(self, motor):
        return list(self.terimler)

    def kahin(self, ad, v):
        d, serbest, hata = self.terimler[ad]
        atama = {a: v.get(a) for a in serbest}
        z_hata = degerlendir(D("Boolean", t01.F, hata), atama, serbest)
        return atama, z_hata, (None if z_hata else degerlendir(d, atama, serbest))

    def karsilastir(self, ad, v, k, mj, motor):
        atama, z_hata, z = k
        m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
        m = None if m_hata else t01.motor_degeri(mj)
        if (z_hata == m_hata) if (z_hata or m_hata) else t01.esit(z, m):
            return None
        ctx = {"elm": self.elm_dizini, "kutuphane": self.ad}
        desen = self.sinifla[motor](ad, atama, z, z_hata, mj, m_hata, m, ctx) or "aciklanamayan"
        ornek = {"girdi": {a: (t01.ms_to_cql(x) if self.terimler[ad][1][a].tip == "DateTime" and x is not None
                               else str(x)) for a, x in atama.items()},
                 "kahin": "HATA" if z_hata else str(z), "motor": str(mj)[:200]}
        return desen, ornek


class T23:
    """OpT3: listeler, demetler, kodlar, değer kümeleri, tek kaynaklı sorgular (k = 3)."""
    ad = "OpT3"
    girdi = t23.GIRDI

    def __init__(self, kut):
        self.ek = {"degerkumeleri": {u: [list(x) for x in ks] for u, ks in t23.DEGERKUMELERI.items()}}
        self.carpim = None

    def hazirla(self, elm_dizini, rng):
        elm = json.loads((elm_dizini / f"{self.ad}.json").read_text(encoding="utf-8"))["library"]
        terimler, ham = {}, []
        for s in elm["statements"]["def"]:
            ad = s["name"]
            if s.get("type") == "FunctionDef":
                continue
            cv = Cevirici(elm_dizini, self.ad, soyut=(self.girdi,), uyum="spec", k=t23.K,
                          degerkumeleri=t23.DEGERKUMELERI)
            try:
                d = cv.tanim(ad)
            except AltKumeDisi:
                continue
            hata = cv.hata_kosulu(ad)
            terimler[ad] = (d, cv.serbest, hata)
            ham += [(t23.tamamla(v, cv.serbest, rng), "cozucu", ad) for v in t23.cozucu_vektorleri(d, cv, hata, rng)]
        self.terimler = terimler
        return terimler, ham

    def aday_rastgele(self, rng):
        return t23.rastgele(rng)

    def saf(self, rng, kip):
        def tam():
            return saf_null(rng, "Integer", kip)

        def zaman():
            return saf_null(rng, "DateTime", kip)

        def kod():
            if rng.random() < NULL_OLASILIGI:
                return None
            return (rng.choice(t23.SISTEMLER), chr(rng.randint(ord("a"), ord("z"))))

        return {"X": tam(), "Y": tam(), "T1": zaman(), "T2": zaman(), "K": kod(),
                "L": [tam() for _ in range(rng.randint(0, t23.K))],
                "Olcumler": [{"deger": tam(), "zaman": zaman(), "kod": kod()} for _ in range(rng.randint(0, t23.K))]}

    def anahtar(self, v):
        return json.dumps(v, sort_keys=True)

    def vaka(self, i, v):
        return {"id": str(i), "kaynaklar": {self.girdi: t23.stub(v)}}

    def motor_tanimlari(self, motor):
        return [a for a in self.terimler if not (motor == "cqf-js" and a in t23.VS_TANIMLARI)]

    def kahin(self, ad, v):
        d, serbest, hata = self.terimler[ad]
        tam = t23.atamaya(v)
        atama = {a: tam[a] for a in serbest}
        z_hata = degerlendir(D("Boolean", z3.BoolVal(False), hata), atama, serbest)
        return atama, z_hata, (None if z_hata else t23.normal_z3(degerlendir(d, atama, serbest)))

    def karsilastir(self, ad, v, k, mj, motor):
        _, z_hata, zd = k
        m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
        if z_hata or m_hata:
            ok = z_hata == m_hata
            z, m = ("HATA" if z_hata else "değer"), ("HATA" if m_hata else mj)
        else:
            z, m = zd, t23.normal_motor(mj)
            ok = t23.esit(z, m)
        if ok:
            return None
        ds = siniflandir_t23.desenler(ad, v, motor, repr(m))
        return (ds[0] if ds else "aciklanamayan"), {"girdi": v, "kahin": repr(z), "motor": repr(m)[:200]}


class T4:
    """OpT4: dize işlemleri; çalışma zamanı hatası koşulu yok, UF içeren tanımlarda kâhin tutarlılık denetler."""
    ad = t4.KUTUPHANE
    girdi = t4.GIRDI

    def __init__(self, kut):
        self.degiskenler = {f"{t4.GIRDI}.{a}": t for a, t in t4.ARAYUZ.items()}
        self.ek = None
        self.carpim = 500

    def _tamamla(self, v, rng):
        return {a: (v[a] if a in v else rng.choice(t4.ADAYLAR[t])) for a, t in self.degiskenler.items()}

    def hazirla(self, elm_dizini, rng):
        elm = json.loads((elm_dizini / f"{self.ad}.json").read_text(encoding="utf-8"))["library"]
        terimler, ham = {}, []
        for s in elm["statements"]["def"]:
            ad = s["name"]
            cv = Cevirici(elm_dizini, self.ad, soyut=(self.girdi,))
            try:
                d = cv.tanim(ad)
            except AltKumeDisi:
                continue
            terimler[ad] = (d, cv.serbest, None)
            listeler = [[(a, v) for v in t4.ADAYLAR[x.tip]] for a, x in cv.serbest.items()]
            carpim = list(itertools.product(*listeler))
            if len(carpim) > self.carpim:
                carpim = rng.sample(carpim, self.carpim)
            ham += [(self._tamamla(dict(c), rng), "sinir", ad) for c in carpim]
            ham += [(self._tamamla(v, rng), "cozucu", ad) for v in t4.cozucu_vektorleri(d, cv.serbest, rng)]
        self.terimler = terimler
        return terimler, ham

    def aday_rastgele(self, rng):
        return self._tamamla({}, rng)

    def saf(self, rng, kip):
        return {a: saf_null(rng, t, kip) for a, t in self.degiskenler.items()}

    def anahtar(self, v):
        return tuple(sorted((a, repr(x)) for a, x in v.items()))

    def vaka(self, i, v):
        return {"id": str(i), "kaynaklar": {self.girdi: t4.stub(v)}}

    def motor_tanimlari(self, motor):
        return list(self.terimler)

    def kahin(self, ad, v):
        d, serbest, _ = self.terimler[ad]
        atama = {a: v.get(a) for a in serbest}
        alt = t4.ikame(atama, serbest)
        nul, val = t4._somut(d.nul, alt), t4._somut(d.v, alt)
        kapali = t4.somut(nul) and (z3.is_true(nul) or t4.somut(val))
        z = (None if z3.is_true(nul) else t4.python_degeri(d.tip, val)) if kapali else None
        return atama, kapali, z, nul, val

    def karsilastir(self, ad, v, k, mj, motor):
        atama, kapali, z, nul, val = k
        d = self.terimler[ad][0]
        if isinstance(mj, dict) and mj.get("t") == "HATA":
            ok, beklenen = False, "HATA"
            z = z if kapali else "değer"
        else:
            beklenen = t4.motor_degeri(mj)
            if kapali:
                ok = t4.esit(z, beklenen)
            else:
                kosul = nul if beklenen is None else z3.And(z3.Not(nul), val == t4._deger_terimi(d.tip, beklenen))
                tek = z3.Solver()
                tek.add(kosul)
                ok = tek.check() == z3.sat
                z = "tutarlı" if ok else "tutarsız"
        if ok:
            return None
        ds = None
        if motor == "cql-execution" and ARALIK_DESENLERI and beklenen != "HATA":
            # İlk sonuçtan sonra eklenen desen (aralik_desen.py). Motor bu girdileri hiç görmedi (ters eğik çizgi
            # literalde siliniyor), bu yüzden öteki desenlerden önce denenir: yalnız değere bakan bir desen
            # (ör. LASTPOS_BOS_DESEN, uzunluk bir eksik) bu sapmayı yanlış nedene bağlayabiliyordu (tohum 14).
            v2 = aralik_desen.dize_kacis(v)
            if v2 is not None:
                _, kapali2, z2, _, _ = self.kahin(ad, v2)
                if kapali2 and t4.esit(z2, beklenen):
                    ds = "DIZE_LITERAL_KACIS"
        if not ds:
            ds = t4.desen(ad, {a.split(".")[-1]: x for a, x in atama.items()}, z, beklenen, motor)
        return (ds or "aciklanamayan"), {"girdi": {a.split(".")[-1]: repr(x) for a, x in atama.items()},
                                         "kahin": repr(z), "motor": repr(beklenen)[:200]}


ADAPTOR = {"OpT0": T01, "OpT0b": T01, "OpT1": T01, "OpT2": T01, "OpT3": T23, "OpT4": T4}


# ---------------------------------------------------------------------------------------------------------------
def calis(kut, tohum, n_saf, n_aday):
    rng = random.Random(tohum)
    k = ADAPTOR[kut](kut)
    elm = Path(tempfile.mkdtemp(prefix="elm_abl_"))
    try:
        subprocess.run(["node", str(t01.ARAC), "cevir", "--dir", str(t01.CQL), "--out", str(elm), k.girdi, kut],
                       check=True, capture_output=True, cwd=t01.ARAC.parent)
        t0 = time.perf_counter()
        terimler, ham = k.hazirla(elm, rng)
        ham += [(k.aday_rastgele(rng), "aday_rastgele", None) for _ in range(n_aday)]
        rng_saf = random.Random(tohum + 1000)
        ham += [(k.saf(rng_saf, "gercekci"), "saf_gercekci", None) for _ in range(n_saf)]
        ham += [(k.saf(rng_saf, "tam"), "saf_tam", None) for _ in range(n_saf)]
        sure_uretim = round(time.perf_counter() - t0, 1)

        dizin, essiz, etiket = {}, [], []
        for v, kaynak, hedef in ham:
            a = k.anahtar(v)
            if a not in dizin:
                dizin[a] = len(essiz)
                essiz.append(v)
                etiket.append([])
            etiket[dizin[a]].append((kaynak, hedef))
        vakalar = [k.vaka(i, v) for i, v in enumerate(essiz)]
        sonuc, sure = {}, {}
        for m in MOTORLAR:
            t0 = time.perf_counter()
            sonuc[m] = t01.motoru_calistir(kut, k.motor_tanimlari(m), vakalar, motor=m, ek=k.ek, ortam={"TZ": "UTC"})
            sure[m] = round(time.perf_counter() - t0, 1)

        t0 = time.perf_counter()
        sabit = {ad for ad, (_, serbest, _) in terimler.items() if not serbest}
        tanimlar = {m: set(k.motor_tanimlari(m)) for m in MOTORLAR}
        tespit = {m: {} for m in MOTORLAR}  # motor -> desen -> kaynak -> tanım-vektör çifti
        tanim_tespit = {m: {} for m in MOTORLAR}  # motor -> desen -> kaynak -> tanım kümesi
        cift = {m: Counter() for m in MOTORLAR}  # bütçe: kaynağa yazılan tanım-vektör çifti
        atlanan = {m: Counter() for m in MOTORLAR}  # motorun bütün vakayı değerlendiremediği vektörler (kaynağa göre)
        ornek = {}
        fark = {}
        for i, v in enumerate(essiz):
            kaynaklar_i = {kk for kk, _ in etiket[i]}
            for m in MOTORLAR:
                if sonuc[m][i]["hata"]:
                    for kk in kaynaklar_i:
                        atlanan[m][kk] += 1
            for ad in terimler:
                ilgili = {kk for kk, h in etiket[i] if h is None or h == ad}
                if ad in sabit:
                    ilgili = {SABIT} if i == 0 else set()
                if not ilgili:
                    continue
                kh = None
                desenler = {}
                for m in MOTORLAR:
                    if ad not in tanimlar[m] or sonuc[m][i]["hata"]:
                        continue
                    for kk in ilgili:
                        cift[m][kk] += 1
                    if kh is None:
                        kh = k.kahin(ad, v)
                    r = k.karsilastir(ad, v, kh, sonuc[m][i]["degerler"].get(ad), m)
                    if r is None:
                        continue
                    desen, orn = r
                    desenler[m] = desen
                    for kk in ilgili:
                        tespit[m].setdefault(desen, Counter())[kk] += 1
                        tanim_tespit[m].setdefault(desen, {}).setdefault(kk, set()).add(ad)
                    yer = ornek.setdefault(f"{m}|{desen}", [])
                    if len(yer) < (8 if desen == "aciklanamayan" else 2):
                        yer.append({"tanim": ad, "kaynak": sorted(ilgili), **orn})
                if desenler and all(ad in tanimlar[m] and not sonuc[m][i]["hata"] for m in MOTORLAR):
                    farkli = json.dumps(sonuc["cqf-js"][i]["degerler"].get(ad), sort_keys=True, default=str) != \
                        json.dumps(sonuc["cql-execution"][i]["degerler"].get(ad), sort_keys=True, default=str)
                    for m, desen in desenler.items():
                        f = fark.setdefault(f"{m}:{desen}", {"motorlar_farkli": 0, "motorlar_ayni": 0})
                        f["motorlar_farkli" if farkli else "motorlar_ayni"] += 1
        sure_kiyas = round(time.perf_counter() - t0, 1)
        uretilen = Counter(kk for _, kk, _ in ham)
        return {"kutuphane": kut, "tohum": tohum, "motorlar": {m: t01.motor_surumu(m) for m in MOTORLAR},
                "sure_s": {"uretim": sure_uretim, **sure, "karsilastirma": sure_kiyas}, "vaka": len(essiz),
                "tanim": len(terimler), "sabit_tanimlar": sorted(sabit), "uretilen_vektor": dict(uretilen),
                "tanim_vektor_cifti": {m: dict(c) for m, c in cift.items()},
                "atlanan_vektor": {m: dict(c) for m, c in atlanan.items()},
                "tespit": {m: {d: dict(c) for d, c in dd.items()} for m, dd in tespit.items()},
                "tanim_tespit": {m: {d: {kk: sorted(s) for kk, s in x.items()} for d, x in dd.items()}
                                 for m, dd in tanim_tespit.items()},
                "motorlar_arasi": fark, "ornek": ornek,
                "aralik": {kip: {t: [str(x) for x in r] for t, r in a.items()} for kip, a in ARALIK.items()}}
    finally:
        shutil.rmtree(elm, ignore_errors=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--kutuphane", nargs="+", default=list(ADAPTOR))
    ap.add_argument("--tohum", type=int, default=5)
    ap.add_argument("--saf", type=int, default=2000)
    ap.add_argument("--aday", type=int, default=200)
    ap.add_argument("--dizin", default=str(BURASI / "ablasyon"))
    ap.add_argument("--pilot", action="store_true", help="yalnız raporlanan koşuların desenleri")
    a = ap.parse_args()
    global ARALIK_DESENLERI
    ARALIK_DESENLERI = not a.pilot
    Path(a.dizin).mkdir(exist_ok=True)
    for kut in a.kutuphane:
        r = calis(kut, a.tohum, a.saf, a.aday)
        yol = Path(a.dizin) / f"{kut}_t{a.tohum}.json"
        yol.write_text(json.dumps(r, indent=1, ensure_ascii=False, default=str), encoding="utf-8")
        print(f"== {kut} tohum {a.tohum}: vaka {r['vaka']} | tanım {r['tanim']} | süre {r['sure_s']} | "
              f"üretilen {r['uretilen_vektor']} | atlanan {r['atlanan_vektor']}", flush=True)
        for m in MOTORLAR:
            print(f"   bütçe {m}: {r['tanim_vektor_cifti'][m]}", flush=True)
            for desen, c in sorted(r["tespit"][m].items()):
                print(f"   {m:14s} {desen:26s} " + "  ".join(f"{x}={c.get(x, 0)}" for x in KAYNAKLAR + [SABIT]),
                      flush=True)


if __name__ == "__main__":
    main()
