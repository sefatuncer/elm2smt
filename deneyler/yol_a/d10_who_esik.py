"""D10'un (cqf-js ay/yıl süresinde ay sonu kırpması yok) WHO aşılama yaş eşiklerine etkisi.

1. WHO SMART Immunizations CQL'inde ay ve yıl cinsinden yaş eşikleri toplanır
   ("Current Patient Age In Months" >= 9 vb.; aylık ve yıllık yaş tanımlarına karşı sayısal karşılaştırmalar).
2. Her eşik m (ay) ve 2015–2024 arasındaki her doğum günü b için, yaşın ilk kez m'ye ulaştığı gün iki kuralla bulunur:
   spesifikasyon (Ek H: b + m ay, ay sonuna kırpılarak) ve cqf-js'in Java ChronoUnit kuralı (motorun kaynağından
   çıkarılan ve ceviri_dogrulama_t5.java_ay ile 1.696 çiftte motora karşı doğrulanan kural).
3. Gün farkı dağılımı raporlanır. Yıl eşikleri yıl kuralıyla sınanır: spesifikasyon Ek H (yıl, 29 Şubat'ta kırpılarak),
   cqf-js ise ceviri_dogrulama_t5.cqf_yil (iki uç Şubat sonuysa yıl farkı, değilse Java ay sayısı / 12).

Çalıştırma (smt/ dizininden): .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/d10_who_esik.py --pkg <paket dizini>
"""
import argparse
import collections
import datetime as dt
import json
import re
import sys
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
sys.path.insert(0, str(SMT / "derlem"))
import ceviri_dogrulama_t5 as t5  # noqa: E402
from anlamsal_kapsam import cql_kaynaklari  # noqa: E402

AY = re.compile(r'"(?:Current Patient Age In Months|[^"]*[Aa]ge[^"]*[Mm]onths?[^"]*)"\s*(>=|>|<=|<|=)\s*(\d+)')
YIL = re.compile(r'"(?:Current Patient Age In Years|[^"]*[Aa]ge[^"]*[Yy]ears?[^"]*)"\s*(>=|>|<=|<|=)\s*(\d+)')


def esikler(pkg):
    ay, yil = collections.Counter(), collections.Counter()
    for _, t in cql_kaynaklari(str(Path(pkg) / "smart.who.int.immunizations.tgz")):
        for op, n in AY.findall(t):
            ay[(op, int(n))] += 1
        for op, n in YIL.findall(t):
            yil[(op, int(n))] += 1
    return ay, yil


def ilk_gun(b: dt.date, m: int, kural, gun_basina=30.4) -> dt.date:
    """Yaşın (ay ya da yıl) ilk kez >= m olduğu gün."""
    g = b + dt.timedelta(days=int(m * gun_basina) - 5)
    while kural(b, g) < m:
        g += dt.timedelta(days=1)
    while kural(b, g - dt.timedelta(days=1)) >= m:
        g -= dt.timedelta(days=1)
    return g


def spec(b, g):
    return t5.kirpmali_sure(t5.gun(b), t5.gun(g), "Month")


def java(b, g):
    return t5.java_ay(dt.datetime(b.year, b.month, b.day), dt.datetime(g.year, g.month, g.day))


def spec_yil(b, g):
    return t5.kirpmali_sure(t5.gun(b), t5.gun(g), "Year")


def java_yil(b, g):
    return t5.cqf_yil(dt.datetime(b.year, b.month, b.day), dt.datetime(g.year, g.month, g.day))[0]


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", required=True)
    a = ap.parse_args()
    ay, yil = esikler(a.pkg)
    print("ay eşikleri:", sorted(ay.items()))
    print("yıl eşikleri:", sorted(yil.items()))
    dogumlar = [dt.date(2015, 1, 1) + dt.timedelta(days=i) for i in range((dt.date(2024, 12, 31) - dt.date(2015, 1, 1)).days + 1)]
    sonuc = {}
    gorevler = [(f"{n} ay", n, java, spec, 30.4) for n in sorted({n for _, n in ay})] +                [(f"{n} yıl", n, java_yil, spec_yil, 365.2) for n in sorted({n for _, n in yil if n > 0})]
    for ad, m, kj, ks, gb in gorevler:
        fark = collections.Counter()
        for b in dogumlar:
            fark[(ilk_gun(b, m, kj, gb) - ilk_gun(b, m, ks, gb)).days] += 1
        etkilenen = sum(c for k, c in fark.items() if k != 0)
        sonuc[ad] = {"dagilim_gun": {str(k): c for k, c in sorted(fark.items())}, "etkilenen_dogum": etkilenen,
                     "oran": round(etkilenen / len(dogumlar), 4)}
        print(f"eşik {ad:7s}: etkilenen doğum günü {etkilenen}/{len(dogumlar)} ({100 * etkilenen / len(dogumlar):.1f}%), "
              f"kayma dağılımı (gün): {dict(sorted(fark.items()))}")
    Path(Path(__file__).resolve().parent / "d10_who_esik.json").write_text(json.dumps(
        {"ay_esikleri": {f"{o} {n}": c for (o, n), c in sorted(ay.items())},
         "yil_esikleri": {f"{o} {n}": c for (o, n), c in sorted(yil.items())},
         "dogum_araligi": ["2015-01-01", "2024-12-31"], "sonuc": sonuc}, indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
