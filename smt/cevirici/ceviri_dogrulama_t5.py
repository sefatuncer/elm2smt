"""Tarih işlemlerinin (Date ve DateTime takvim işlemleri) çeviri doğrulaması: ELM->Z3 çevirisi ile CQL
motorlarının diferansiyel karşılaştırması.

Stub `GirdiT` kütüphanesi (testler/cql/GirdiT.cql) iki Date, bir DateTime ve bir Integer içerir; her vaka bu
kütüphanenin literal değerli bir kopyasıdır. Değerlendirme zamanı (Now/Today) vaka başına motora verilir
(`simdi`, UTC); çevirideki karşılığı ortak serbest değişken `sistem.Now`. Motor süreci TZ=UTC ile çalışır
(değerlendirme saat dilimi UTC; V2). Test kütüphanesi `OpT5`.

Vektörler: ay sonu, 29 Şubat, yıl sonu, hafta sınırı (Cumartesi/Pazar) içeren aday değerlerin kartezyen çarpımı
(sınırlı), sonucun her davranışı (null, değerler, hata) için çözücü modelleri ve rastgele vektörler.

Uyuşmazlıklar adlandırılmış desenlerle sınıflandırılır; açıklanamayan uyuşmazlık sıfır olmalıdır. Desenler:
  KIRPMASIZ_SURE          ay/yıl süresi Java ChronoUnit kuralıyla: ay sonu kırpılmıyor, bitiş saati önceyse gün geri
  SUBAT_SONU_YIL_FARKI    iki değer de Şubat'ın son günü: yıl farkı, saat yok sayılıyor
  HAFTA_FARKI_GUN_SAYISI  hafta farkı Pazar sınırı yerine gün farkının 7'ye bölümü
  YAS_TARIHE_INDIRGEME    CalculateAge(DateTime) yıl/ay: doğum zamanı tarihe indirgenip bugünün tarihine göre
  TASMA_NULL              Date/DateTime aralık dışı sonuç: hata yerine null (aralık sınırında yayılımı dahil)
  TASMA_YIL0              aralık dışı sonuç tam 0000-01-01T00:00:00.000 ise null yerine bu değer döndürülüyor;
                          cql-execution Time'ı yıl 0, 1 Ocak olarak tuttuğu için değer Time gibi yazılıyor
  GECERSIZ_TARIH_DONUYOR  Date(y, m, g) geçersiz bileşenle var olmayan bir tarih döndürüyor
  D1_NULL_SINIRLI_ARALIK  iki sınırı null aralık null kabul ediliyor
  D2_GECERSIZ_ARALIK      geçersiz aralık (başlangıç > bitiş) hata vermiyor
  V_BELIRSIZLIK           açık null uçta motor Uncertainty döndürüyor; çevirici null'a yaklaşıklıyor

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/ceviri_dogrulama_t5.py --motor cqf-js|cql-execution [--carpim 400]
      [--json DOSYA] [--sifir-bekle]
"""

from __future__ import annotations

import argparse
import calendar
import datetime as dt
import itertools
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceviri_dogrulama import (ARAC, CQL, cql_to_ms, esit, motor_surumu, motoru_calistir,  # noqa: E402
                              ms_to_cql)
from elm2smt import EPOCH, AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402

KUTUPHANE, GIRDI = "OpT5", "GirdiT"
ARAYUZ = {"D1": "Date", "D2": "Date", "T1": "DateTime", "I": "Integer"}
SIMDI = "sistem.Now"
# Bilinçli olarak alt küme dışı tanımlar (Date-DateTime karışımı; ofsetli literal ile takvim işlemi).
BEKLENEN_DISI = {"KarisikDisi", "OfsetliDisi"}

EP = dt.date(1970, 1, 1).toordinal()
DK = 86_400_000


def gun(d: dt.date) -> int:
    return d.toordinal() - EP


def tarih(g: int) -> dt.date:
    return dt.date.fromordinal(g + EP)


def ms(t: dt.datetime) -> int:
    return int((t - EPOCH) / dt.timedelta(milliseconds=1))


ADAY_TARIH = [None] + [gun(dt.date(*x)) for x in [
    (1990, 6, 15), (2000, 2, 29), (2001, 2, 28), (2001, 3, 1), (2011, 12, 31), (2012, 1, 1), (2012, 1, 31),
    (2012, 2, 29), (2012, 3, 31), (2013, 2, 28), (2014, 1, 31), (2014, 2, 28), (2023, 2, 28), (2024, 1, 31),
    (2024, 2, 28), (2024, 2, 29), (2024, 3, 1), (2024, 3, 31), (2024, 4, 30), (2025, 12, 27), (2025, 12, 28),
    (2025, 12, 31), (2026, 1, 1), (2026, 1, 3), (2026, 1, 4)]]
ADAY_ZAMAN = [None] + [ms(dt.datetime(*x)) for x in [
    (2024, 2, 29, 0, 0, 0), (2024, 2, 29, 23, 59, 59, 999000), (2024, 1, 31, 10, 0, 0), (2024, 3, 31, 0, 0, 0),
    (2025, 12, 31, 23, 59, 59, 999000), (2026, 1, 1, 0, 0, 0), (2026, 1, 1, 10, 0, 0), (2026, 1, 3, 23, 0, 0),
    (2026, 1, 4, 1, 0, 0), (2000, 2, 29, 12, 0, 0), (1990, 6, 15, 8, 30, 0), (2025, 1, 31, 10, 0, 0)]]
ADAY_SIMDI = [ms(dt.datetime(*x)) for x in [
    (2026, 1, 1, 10, 0, 0), (2024, 2, 29, 23, 59, 59, 999000), (2024, 3, 1, 0, 0, 0), (2025, 3, 31, 12, 0, 0),
    (2026, 1, 4, 0, 0, 0), (2025, 2, 28, 10, 0, 0), (2024, 2, 29, 9, 0, 0)]]
ADAY_INT = [None, -1, 0, 1, 2]
ADAYLAR = {"Date": ADAY_TARIH, "DateTime": ADAY_ZAMAN, "Integer": ADAY_INT}
SINIR = {"Date": (gun(dt.date(1990, 1, 1)), gun(dt.date(2030, 12, 31))),
         "DateTime": (ms(dt.datetime(1990, 1, 1)), ms(dt.datetime(2030, 12, 31))),
         "Integer": (-1000, 1000)}


def literal(tip, val):
    if val is None:
        return f"null as {tip}"
    if tip == "Date":
        return "@" + tarih(val).isoformat()
    if tip == "DateTime":
        return ms_to_cql(val)
    if tip == "Integer":
        return str(int(val))
    raise ValueError(tip)


def stub(atama: dict) -> str:
    satirlar = [f"library {GIRDI} version '0.1.0'"]
    for ad, tip in ARAYUZ.items():
        satirlar.append(f'define "{ad}": {literal(tip, atama.get(f"{GIRDI}.{ad}"))}')
    return "\n".join(satirlar)


def tum_degiskenler():
    ds = {f"{GIRDI}.{a}": t for a, t in ARAYUZ.items()}
    ds[SIMDI] = "Simdi"
    return ds


def aday(tip):
    return ADAY_SIMDI if tip == "Simdi" else ADAYLAR[tip]


def tamamla(atama: dict, rng) -> dict:
    tam = dict(atama)
    for ad, tip in tum_degiskenler().items():
        if ad not in tam:
            tam[ad] = rng.choice(aday(tip))
    return tam


def cozucu_vektorleri(cv: Cevirici, d: D, hata, rng, n_her=2):
    if d.tip in ("Interval", "List"):
        return []
    hedefler = [d.nul, z3.Not(d.nul)]
    if d.tip == "Boolean":
        hedefler = [d.nul, z3.And(z3.Not(d.nul), d.v), z3.And(z3.Not(d.nul), z3.Not(d.v))]
    if not z3.is_false(z3.simplify(hata)):
        hedefler = [z3.And(z3.Not(hata), h) for h in hedefler] + [hata]
    out = []
    for h in hedefler:
        s = z3.Solver()
        s.set("random_seed", rng.randint(0, 10_000))
        s.set("timeout", 20_000)
        s.add(h, *cv.kisitlar)
        s.push()
        for ad, x in cv.serbest.items():
            lo, hi = SINIR["DateTime" if ad == SIMDI else x.tip]
            s.add(x.v >= lo, x.v <= hi)
        if s.check() != z3.sat:
            # Okunur aralıkta karşılanamayan hedef (ör. 0001-9999 dışına taşan tarih aritmetiği hatası): yalnız
            # çevirinin kendi kısıtlarıyla (CQL değer aralığı) yeniden denenir.
            s.pop()
        for _ in range(n_her):
            if s.check() != z3.sat:
                break
            m = s.model()
            vek, engel = {}, []
            for ad, x in cv.serbest.items():
                nul = z3.is_true(m.eval(x.nul, model_completion=True))
                engel.append(x.nul != m.eval(x.nul, model_completion=True))
                if nul:
                    vek[ad] = None
                    continue
                val = m.eval(x.v, model_completion=True)
                engel.append(x.v != val)
                vek[ad] = val.as_long()
            out.append(vek)
            s.add(z3.Or(engel) if engel else z3.BoolVal(False))
    return out


# ---- motor değerleri ----
def motor_degeri(j):
    if j is None:
        return None
    t = j.get("t")
    if t == "Boolean":
        return bool(j["v"])
    if t == "Integer":
        return int(j["v"])
    if t in ("Date", "DateTime") and re.match(r"@?(-\d+|\d{5,}|0000)-", j["v"]):
        # 0001-9999 dışında bir değer (ör. google-cql taşmada @10000-01-01 döndürüyor): CQL değeri değil.
        return ("ARALIK_DISI", j["v"])
    if t == "Date":
        m = re.fullmatch(r"@?(\d{4})-(\d\d)-(\d\d)", j["v"])
        try:
            return gun(dt.date(*map(int, m.groups())))
        except (AttributeError, ValueError):
            return ("GECERSIZ_TARIH", j["v"])
    if t == "DateTime":
        if re.fullmatch(r"\d\d:\d\d:\d\d\.\d{3}", j["v"]):
            # cql-execution Time'ı yıl 0, 1 Ocak tarihli DateTime olarak tutar (isTime); 0000-01-01T00:00:00.000
            # sonucunu bu yüzden Time gibi yazar. Aralık dışı bir değerdir.
            return ("YIL0", j["v"])
        return cql_to_ms(j["v"])
    return ("?", j)


# ---- adlandırılmış ayrışma desenleri ----
def _an(x: int, dt_mi: bool) -> dt.datetime:
    """Date (gün sayısı) ya da DateTime (UTC ms) -> naive datetime (UTC)."""
    return EPOCH + dt.timedelta(milliseconds=x) if dt_mi else dt.datetime.combine(tarih(x), dt.time())


def java_ay(a: dt.datetime, b: dt.datetime) -> int:
    """Java ChronoUnit.MONTHS.between(LocalDateTime): bitiş saati başlangıç saatinden önceyse bitiş tarihi bir gün
    geri (sonraysa ileri) alınır; ay farkı gün karşılaştırmasıyla, ay sonu kırpılmadan bulunur."""
    son = (b.year, b.month, b.day)
    if b.date() > a.date() and b.time() < a.time():
        son = _ymd_kaydir(b.date(), -1)
    elif b.date() < a.date() and b.time() > a.time():
        son = _ymd_kaydir(b.date(), 1)
    pa = (a.year * 12 + a.month) * 32 + a.day
    pb = (son[0] * 12 + son[1]) * 32 + son[2]
    return _trunc(pb - pa, 32)


def _ymd_kaydir(d: dt.date, k: int) -> tuple[int, int, int]:
    """d'yi k (±1) gün kaydırır; 0001-9999 dışına taşarsa bileşenleri yine verir (Java LocalDate gibi)."""
    try:
        e = d + dt.timedelta(days=k)
        return e.year, e.month, e.day
    except OverflowError:
        return (10000, 1, 1) if k > 0 else (0, 12, 31)


def _subat_sonu(d) -> bool:
    return d.month == 2 and d.day == calendar.monthrange(d.year, 2)[1]


def cqf_yil(a: dt.datetime, b: dt.datetime) -> tuple[int, str]:
    """cqf motorunun yıl süresi: iki değer de Şubat'ın son günüyse yıl farkı (saat yok sayılır); değilse
    Java ChronoUnit.YEARS.between (ay sayısı / 12, sıfıra doğru)."""
    if _subat_sonu(a) and _subat_sonu(b):
        return b.year - a.year, "SUBAT_SONU_YIL_FARKI"
    return _trunc(java_ay(a, b), 12), "KIRPMASIZ_SURE"


def _trunc(x, k):
    q = abs(x) // k
    return q if x >= 0 else -q


def _ekle(d: dt.date, adet: int, birim: str) -> dt.date:
    top = d.year * 12 + d.month - 1 + adet * (12 if birim == "Year" else 1)
    y, m = top // 12, top % 12 + 1
    return dt.date(y, m, min(d.day, calendar.monthrange(y, m)[1]))


def kirpmali_sure(ga: int, gb: int, birim: str) -> int:
    """Gün sayıları arasında tam takvim yılı/ayı (Ek H tanımı, ayda gün yoksa ayın son günü)."""
    if gb < ga:
        return -kirpmali_sure(gb, ga, birim)
    a, b, n = tarih(ga), tarih(gb), 0
    while not _tasar(ga, n + 1, birim) and _ekle(a, n + 1, birim) <= b:
        n += 1
    return n


AY_SURESI = {"DurMo": ("D1", "D2"), "AgeMo": ("D1", "D2"), "DTDurMo": ("T1", SIMDI), "DTAgeMoNow": ("T1", SIMDI)}
YIL_SURESI = {"DurY": ("D1", "D2"), "AgeY": ("D1", "D2"), "DTDurY": ("T1", SIMDI), "DTAgeY": ("T1", SIMDI)}
HAFTA_FARKI = {"DiffWk": ("D1", "D2"), "DTDiffWk": ("T1", SIMDI)}
TASMA = {"DTasma", "DTasmaAlt", "DTasmaYil", "DPlus1Mo", "DPlus1Y", "DMinus13Mo", "DPlus2Wk", "DPlus10D",
         "DTPlusMo", "DTMinusY"}
NULL_SINIRLI_ARALIK = {"DIn", "DInOpen"}  # D1 null iken aralığın iki sınırı da null
TASMA_YAYILIMI = {"DIn", "DInOpen", "SonBirAy"}  # aralık sınırında taşabilen aritmetik


def _tasar(g: int, adet: int, birim: str) -> bool:
    """Gün sayısı g'ye adet birim (yıl/ay) eklemek 0001-9999 aralığından taşar mı?"""
    try:
        _ekle(tarih(g), adet, birim)
        return False
    except ValueError:
        return True


def _deger(atama, ad):
    return atama.get(ad if ad == SIMDI else f"{GIRDI}.{ad}")


def siniflandir(ad, atama, z, z_hata, m, m_hata):
    """Uyuşmazlığı adlandırılmış bir desene bağlar; bağlanamazsa None."""
    if ad in AY_SURESI and not z_hata and not m_hata and isinstance(m, int):
        x, y = (_deger(atama, a) for a in AY_SURESI[ad])
        if x is not None and y is not None:
            dt_mi = AY_SURESI[ad][0] == "T1"
            if m == java_ay(_an(x, dt_mi), _an(y, dt_mi)):
                return "KIRPMASIZ_SURE"
    if ad in YIL_SURESI and not z_hata and not m_hata and isinstance(m, int):
        x, y = (_deger(atama, a) for a in YIL_SURESI[ad])
        if x is not None and y is not None:
            dt_mi = YIL_SURESI[ad][0] == "T1"
            deger, desen = cqf_yil(_an(x, dt_mi), _an(y, dt_mi))
            if m == deger:
                return desen
    if ad in NULL_SINIRLI_ARALIK and not z_hata and not m_hata and _deger(atama, "D1") is None and m is False:
        return "D1_NULL_SINIRLI_ARALIK"
    if ad in HAFTA_FARKI and not z_hata and not m_hata and isinstance(m, int):
        x, y = (_deger(atama, a) for a in HAFTA_FARKI[ad])
        if x is not None and y is not None:
            gx, gy = (x // DK, y // DK) if HAFTA_FARKI[ad][0] == "T1" else (x, y)
            if m == _trunc(gy - gx, 7):
                return "HAFTA_FARKI_GUN_SAYISI"
    if ad == "DTAgeMoNow" and not z_hata and not m_hata and isinstance(m, int):
        # Yıl/ay hassasiyetli CalculateAge(DateTime): doğum zamanı tarihe indirgenip bugüne göre hesaplanıyor.
        x, y = _deger(atama, "T1"), _deger(atama, SIMDI)
        if x is not None and m == kirpmali_sure(x // DK, y // DK, "Month"):
            return "YAS_TARIHE_INDIRGEME"
    if ad == "DStartOpen" and z_hata and not m_hata:
        x, y = _deger(atama, "D1"), _deger(atama, "D2")
        if x is not None and y is not None and x >= y:
            return "D2_GECERSIZ_ARALIK"
    if ad in TASMA and z_hata and not m_hata and m is None:
        return "TASMA_NULL"
    if ad in TASMA and z_hata and not m_hata and isinstance(m, tuple) and m[0] == "YIL0":
        return "TASMA_YIL0"
    if ad in TASMA_YAYILIMI and z_hata and not m_hata and isinstance(m, bool):
        # Taşan aritmetik null verdi ve aralık null uçla değerlendirildi: kapalı null uç tipin uç değeri, açık null
        # uç bilinmiyor. Motor değeri bu ikameyle tutarlıysa desen budur.
        d1, d2 = _deger(atama, "D1"), _deger(atama, "D2")
        if ad in ("DIn", "DInOpen") and d1 is not None and d2 is not None and _tasar(d1, 1, "Month"):
            if (ad == "DIn" and m == (d2 >= d1)) or (ad == "DInOpen" and d2 <= d1 and m is False):
                return "TASMA_NULL"
        if ad == "SonBirAy" and d1 is not None:
            bugun = _deger(atama, SIMDI) // DK
            if _tasar(bugun, -1, "Month") and m == (d1 <= bugun):
                return "TASMA_NULL"
    if ad == "DateCtorGecersiz" and z_hata and not m_hata and isinstance(m, tuple) and m[0] == "GECERSIZ_TARIH":
        return "GECERSIZ_TARIH_DONUYOR"
    if not z_hata and not m_hata and z is None and isinstance(m, tuple) and m[0] == "?" \
            and isinstance(m[1], dict) and m[1].get("t") == "Uncertainty":
        # Açık null uç: motor spesifikasyondaki belirsizliği (Uncertainty) döndürüyor; çevirici null'a yaklaşıklıyor.
        return "V_BELIRSIZLIK"
    return None


def dogrula(motor: str, tohum: int, n_rastgele: int, carpim: int = 400):
    elm_dizini = Path(tempfile.mkdtemp(prefix="elm_t5_"))
    try:
        return _dogrula(elm_dizini, motor, tohum, n_rastgele, carpim)
    finally:
        shutil.rmtree(elm_dizini, ignore_errors=True)


def _dogrula(elm_dizini, motor, tohum, n_rastgele, carpim):
    rng = random.Random(tohum)
    subprocess.run(["node", str(ARAC), "cevir", "--dir", str(CQL), "--out", str(elm_dizini), GIRDI, KUTUPHANE],
                   check=True, capture_output=True, cwd=ARAC.parent)
    cv0 = Cevirici(elm_dizini, KUTUPHANE, soyut=(GIRDI,))
    terimler, disi, vektorler = {}, {}, []
    for ad in cv0.tanimlar():
        cv = Cevirici(elm_dizini, KUTUPHANE, soyut=(GIRDI,))
        try:
            d = cv.tanim(ad)
            hata = cv.hata_kosulu(ad)
        except AltKumeDisi as e:
            disi[ad] = str(e)
            continue
        terimler[ad] = (d, cv.serbest, hata)
        listeler = [[(a, v) for v in aday("Simdi" if a == SIMDI else x.tip)] for a, x in cv.serbest.items()]
        secim = list(itertools.product(*listeler))
        if len(secim) > carpim:
            secim = rng.sample(secim, carpim)
        vektorler += [tamamla(dict(c), rng) for c in secim]
        vektorler += [tamamla(v, rng) for v in cozucu_vektorleri(cv, d, hata, rng)]
    vektorler += [tamamla({}, rng) for _ in range(n_rastgele)]

    gorulen, essiz = set(), []
    for v in vektorler:
        if v.get(SIMDI) is None:
            v[SIMDI] = rng.choice(ADAY_SIMDI)  # değerlendirme zamanı null olamaz
        k = tuple(sorted(v.items()))
        if k not in gorulen:
            gorulen.add(k)
            essiz.append(v)

    vakalar = [{"id": str(i), "kaynaklar": {GIRDI: stub(v)}, "simdi": v[SIMDI]} for i, v in enumerate(essiz)]
    ifadeler = list(terimler)
    sonuc = motoru_calistir(KUTUPHANE, ifadeler, vakalar, motor=motor, ortam={"TZ": "UTC"})

    rapor = {ad: {"vektor": 0, "uyusmazlik": 0, "aciklanamayan": 0, "desen": {}, "ornekler": [], "dagilim": {}}
             for ad in ifadeler}
    motor_hatalari = []
    for v, r in zip(essiz, sonuc):
        if r["hata"]:
            motor_hatalari.append({"vektor": {a: str(x) for a, x in v.items()}, "hata": r["hata"]})
            continue
        for ad in ifadeler:
            d, serbest, hata = terimler[ad]
            atama = {a: v.get(a) for a in serbest}
            mj = r["degerler"].get(ad)
            if isinstance(mj, dict) and mj.get("t") == "DERLEME":  # motor tanımı ayrıştıramıyor (google-cql)
                rapor[ad]["desteksiz"] = rapor[ad].get("desteksiz", 0) + 1
                continue
            m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
            z_hata = degerlendir(D("Boolean", z3.BoolVal(False), hata), atama, serbest)
            x = rapor[ad]
            x["vektor"] += 1
            if z_hata or m_hata:
                z, m = ("HATA" if z_hata else None), ("HATA" if m_hata else motor_degeri(mj))
                ok = z_hata == m_hata
                if not z_hata:
                    z = degerlendir(d, atama, serbest)
            else:
                z, m = degerlendir(d, atama, serbest), motor_degeri(mj)
                ok = esit(z, m)
            anahtar = "HATA" if z_hata else ("null" if z is None else str(z) if isinstance(z, bool) else "değer")
            x["dagilim"][anahtar] = x["dagilim"].get(anahtar, 0) + 1
            if ok:
                continue
            x["uyusmazlik"] += 1
            desen = siniflandir(ad, v, z, z_hata, m, m_hata)
            if desen is None:
                x["aciklanamayan"] += 1
                desen = "aciklanamayan"
            x["desen"][desen] = x["desen"].get(desen, 0) + 1
            if sum(1 for o in x["ornekler"] if o["desen"] == desen) < 5:
                x["ornekler"].append({"desen": desen, "girdi": _okunur(v, serbest), "z3": str(z), "motor": str(mj)})
    return {"kutuphane": KUTUPHANE, "motor": motor, "motor_surumu": motor_surumu(motor), "vaka_sayisi": len(essiz),
            "tanimlar": rapor, "alt_kume_disi": disi, "motor_hatalari": motor_hatalari[:5],
            "motor_hata_sayisi": len(motor_hatalari)}


def _okunur(v, serbest):
    out = {}
    for a in serbest:
        x = v.get(a)
        tip = "DateTime" if a == SIMDI else ARAYUZ[a.split(".", 1)[1]]
        out[a] = None if x is None else (literal(tip, x) if tip in ("Date", "DateTime") else x)
    return out


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--motor", default="cqf-js", choices=["cqf-js", "cql-execution", "google-cql"])
    ap.add_argument("--tohum", type=int, default=5)
    ap.add_argument("--rastgele", type=int, default=200)
    ap.add_argument("--carpim", type=int, default=400, help="tanım başına aday çarpımından en çok bu kadar vektör")
    ap.add_argument("--json", default=None)
    ap.add_argument("--sifir-bekle", action="store_true",
                    help="açıklanamayan uyuşmazlık, motor hatası ya da beklenmeyen alt küme dışı tanım varsa 1 koduyla çık")
    a = ap.parse_args()
    r = dogrula(a.motor, a.tohum, a.rastgele, a.carpim)
    Path(a.json or (Path(__file__).resolve().parent / "testler" / f"dogrulama_t5_{a.motor}.json")).write_text(
        json.dumps(r, indent=1, ensure_ascii=False), encoding="utf-8")
    t = r["tanimlar"].values()
    desenler = {}
    for x in t:
        for k, n in x["desen"].items():
            desenler[k] = desenler.get(k, 0) + n
    print(f"OpT5 | motor {r['motor']} {r['motor_surumu']} | vaka {r['vaka_sayisi']} | tanım {len(r['tanimlar'])} | "
          f"karşılaştırma {sum(x['vektor'] for x in t)} | uyuşmazlık {sum(x['uyusmazlik'] for x in t)} | "
          f"açıklanamayan {sum(x['aciklanamayan'] for x in t)} | alt küme dışı {len(r['alt_kume_disi'])} | "
          f"motor hatası {r['motor_hata_sayisi']}")
    for k, n in sorted(desenler.items()):
        print(f"  desen {k}: {n}")
    for ad, x in r["tanimlar"].items():
        if x["uyusmazlik"]:
            print(f"  ! {ad}: {x['uyusmazlik']}/{x['vektor']} {x['desen']}  örnek: {x['ornekler'][0]}")
    tek = [ad for ad, x in r["tanimlar"].items() if len(x["dagilim"]) < 2 and ad not in
           ("DTasma", "DTasmaAlt", "DTasmaYil", "DateCtor", "DateCtorGecersiz", "Bugun")]
    if tek:
        print("  tek davranış gözlenen tanımlar:", ", ".join(tek))
    for ad, e in r["alt_kume_disi"].items():
        print(f"  - alt küme dışı: {ad}: {e}")
    for h in r["motor_hatalari"][:2]:
        print(f"  motor hatası: {h['hata'][:200]}")
    if a.sifir_bekle:
        beklenmeyen = set(r["alt_kume_disi"]) ^ BEKLENEN_DISI
        kusur = sum(x["aciklanamayan"] for x in t) + r["motor_hata_sayisi"] + len(beklenmeyen)
        if kusur:
            sys.exit(f"--sifir-bekle: {kusur} açıklanamayan uyuşmazlık / motor hatası / beklenmeyen alt küme durumu "
                     f"({sorted(beklenmeyen)})")


if __name__ == "__main__":
    main()
