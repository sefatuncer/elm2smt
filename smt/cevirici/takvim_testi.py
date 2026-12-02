"""Takvim çekirdeğinin (elm2smt: gün sayısı <-> yıl/ay/gün, ay uzunluğu, yıl/ay ekleme, yıl/ay süresi, hafta numarası)
somut değerlerde Python datetime'a ve CQL Ek H örneklerine karşı sınanması.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/takvim_testi.py
"""
import calendar
import datetime as dt
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import z3  # noqa: E402
import elm2smt as E  # noqa: E402

EP = dt.date(1970, 1, 1).toordinal()


def gun(d):
    return d.toordinal() - EP


def somut(t):
    return z3.simplify(t).as_long()


rng = random.Random(3)
hata = 0
# 1) dönüşümler: uçlar + rastgele + artık yıl çevreleri
ornekler = [dt.date(1, 1, 1), dt.date(9999, 12, 31), dt.date(1969, 12, 31), dt.date(1970, 1, 1),
            dt.date(2000, 2, 29), dt.date(1900, 2, 28), dt.date(1900, 3, 1), dt.date(2100, 2, 28), dt.date(1600, 2, 29)]
ornekler += [dt.date.fromordinal(rng.randint(1, dt.date(9999, 12, 31).toordinal())) for _ in range(3000)]
for d in ornekler:
    y, m, g = (somut(t) for t in E._gun_bilesenleri(gun(d)))
    if (y, m, g) != (d.year, d.month, d.day):
        hata += 1
        print("bilesen", d, (y, m, g))
    if somut(E._gun_sayisi(d.year, d.month, d.day)) != gun(d):
        hata += 1
        print("gun_sayisi", d)
    if somut(E._ay_uzunlugu(z3.IntVal(d.year), z3.IntVal(d.month))) != calendar.monthrange(d.year, d.month)[1]:
        hata += 1
        print("ay_uzunlugu", d)


# 2) ay/yıl ekleme: Python ile kırpmalı başvuru
def ekle_py(d, adet, birim):
    if birim == "Year":
        y, m = d.year + adet, d.month
    else:
        top = d.year * 12 + d.month - 1 + adet
        y, m = top // 12, top % 12 + 1
    return dt.date(y, m, min(d.day, calendar.monthrange(y, m)[1]))


for _ in range(3000):
    d = dt.date.fromordinal(rng.randint(dt.date(1800, 1, 1).toordinal(), dt.date(2200, 1, 1).toordinal()))
    birim = rng.choice(["Year", "Month"])
    adet = rng.randint(-40, 40)
    if somut(E._takvim_ekle(gun(d), adet, birim)) != gun(ekle_py(d, adet, birim)):
        hata += 1
        print("ekle", d, adet, birim)


# 3) süre: başvuru tanımı = en büyük n (a + n birim <= b), ters yönde -(b'den a'ya)
def sure_py(a, b, birim):
    if b < a:
        return -sure_py(b, a, birim)
    n = 0
    while ekle_py(a, n + 1, birim) <= b:
        n += 1
    return n


for _ in range(2000):
    a = dt.date.fromordinal(rng.randint(dt.date(1995, 1, 1).toordinal(), dt.date(2005, 1, 1).toordinal()))
    b = a + dt.timedelta(days=rng.randint(-800, 800))
    if rng.random() < 0.3:  # ay sonu ve 29 Şubat odaklı
        a = rng.choice([dt.date(2000, 2, 29), dt.date(2000, 1, 31), dt.date(1999, 3, 31), dt.date(2000, 5, 31)])
        b = a + dt.timedelta(days=rng.randint(-400, 400))
    for birim in ("Year", "Month"):
        z = somut(E._takvim_suresi(birim, z3.IntVal(gun(a)), 0, z3.IntVal(gun(b)), 0))
        if z != sure_py(a, b, birim):
            hata += 1
            print("sure", a, b, birim, z, sure_py(a, b, birim))

# 4) Ek H örnekleri ve resmi testler (tarih kısmı)
ek_h = [
    ("Year", (2012, 3, 10), (2013, 2, 18), 0), ("Year", (2012, 3, 10), (2013, 3, 10), 1),
    ("Year", (2012, 3, 10), (2013, 3, 20), 1), ("Year", (2012, 2, 20), (2014, 2, 10), 1),
    ("Year", (2012, 2, 29), (2014, 2, 28), 2), ("Year", (2012, 3, 10), (2013, 8, 15), 1),
    ("Year", (2012, 2, 20), (2011, 3, 19), 0), ("Year", (2013, 5, 11), (2012, 5, 11), -1),
    ("Year", (2013, 5, 15), (2012, 5, 10), -1), ("Year", (2013, 3, 20), (2011, 3, 30), -1),
    ("Year", (2014, 8, 12), (2013, 5, 14), -1), ("Year", (2015, 11, 5), (2013, 3, 29), -2),
    ("Month", (2012, 3, 1), (2012, 3, 31), 0), ("Month", (2012, 3, 10), (2013, 6, 30), 15),
    ("Month", (2012, 3, 10), (2013, 1, 9), 9), ("Month", (2013, 10, 15), (2013, 10, 2), 0),
    ("Month", (2014, 5, 10), (2013, 1, 8), -16), ("Month", (2012, 6, 11), (2011, 8, 21), -9),
    ("Month", (2014, 1, 31), (2014, 2, 1), 0), ("Year", (2011, 12, 31), (2012, 1, 1), 0),
    ("Month", (2014, 1, 1), (2014, 3, 1), 2), ("Month", (2014, 1, 1), (2014, 3, 15), 2),
]
for birim, a, b, beklenen in ek_h:
    z = somut(E._takvim_suresi(birim, z3.IntVal(gun(dt.date(*a))), 0, z3.IntVal(gun(dt.date(*b))), 0))
    if z != beklenen:
        hata += 1
        print("Ek H", birim, a, b, z, beklenen)

# 5) hafta sınırı Pazar: 2000-10-15 Pazar, 2000-10-28 Cumartesi (1), 2000-10-29 Pazar (2)
for a, b, beklenen in [((2000, 10, 15), (2000, 10, 28), 1), ((2000, 10, 15), (2000, 10, 29), 2),
                       ((2012, 3, 10), (2012, 3, 24), 2), ((1970, 1, 3), (1970, 1, 4), 1), ((1970, 1, 4), (1970, 1, 3), -1)]:
    z = somut(E._hafta_no(gun(dt.date(*b))) - E._hafta_no(gun(dt.date(*a))))
    if z != beklenen:
        hata += 1
        print("hafta", a, b, z, beklenen)

print("hata:", hata)
sys.exit(1 if hata else 0)
