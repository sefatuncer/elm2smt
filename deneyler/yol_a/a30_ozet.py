"""Çoğunluk oyu özeti: beş tohumun (uc_motor_kahin.json = tohum 7, tohumlar/a30_t11..t14.json; OpT0b: tohumlar/a30_opt0b_t*.json)
çift düzeyindeki sınıf oranları (en küçük–en büyük) ve çoğunluk yanlış / ortak hata çiftlerinin tanım ve motor kümesi
dökümü. İmza dökümü (uc_motor_kahin.py'nin "imza" alanı) varsa onu da yazar.

Çalıştırma (smt/ dizininden): .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/a30_ozet.py [--imza DOSYA]
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

YOL = Path(__file__).resolve().parent
SINIFLAR = ["cogunluk_dogru", "cogunluk_yanlis", "cogunluk_yok", "ortak_hata", "karsilastirilamaz"]


def yukle():
    kayit = defaultdict(dict)  # kutuphane -> tohum -> sonuç
    dosyalar = [YOL / "uc_motor_kahin.json"] + sorted((YOL / "tohumlar").glob("a30_t*.json")) \
        + sorted((YOL / "tohumlar").glob("a30_opt0b_t*.json"))
    for f in dosyalar:
        for r in json.loads(f.read_text(encoding="utf-8")):
            kayit[r["kutuphane"]][r["tohum"]] = r
    return kayit


def aralik(xs, yuzde=False):
    lo, hi = min(xs), max(xs)
    if yuzde:
        return f"{lo:.1f}" if abs(hi - lo) < 0.05 else f"{lo:.1f}–{hi:.1f}"
    return f"{lo:,}" if lo == hi else f"{lo:,}–{hi:,}"


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--imza", default=None, help="imza alanı olan bir uc_motor_kahin JSON'u")
    a = ap.parse_args()
    kayit = yukle()
    print("| Kütüphane | Tohum | Vaka | Çift | Sapan çift | Çoğunluk doğru | Çoğunluk yanlış | Çoğunluk yok | Ortak hata | "
          "Karşılaştırılamaz | Oy isabeti (doğru / (doğru + yanlış)) |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for kut in ["OpT0b", "OpT1", "OpT4", "OpT5"]:
        if kut not in kayit:
            continue
        rs = [kayit[kut][t] for t in sorted(kayit[kut])]
        sap = [sum(r["sinif"].get(k, 0) for k in SINIFLAR) for r in rs]
        satir = [kut, ",".join(str(r["tohum"]) for r in rs), aralik([r["vaka"] for r in rs]),
                 aralik([r["cift"] for r in rs]), aralik(sap)]
        for k in SINIFLAR:
            ns = [r["sinif"].get(k, 0) for r in rs]
            ps = [100 * n / s if s else 0 for n, s in zip(ns, sap)]
            satir.append(f"{aralik(ns)} ({aralik(ps, True)} %)")
        isabet = [100 * r["sinif"].get("cogunluk_dogru", 0) /
                  max(1, r["sinif"].get("cogunluk_dogru", 0) + r["sinif"].get("cogunluk_yanlis", 0)) for r in rs]
        satir.append(f"{aralik(isabet, True)} %")
        print("| " + " | ".join(satir) + " |")
    print()
    print("Kâhin somut değil (OpT4) ve en az bir motorun desteklemediği çiftler:")
    for kut in sorted(kayit):
        rs = list(kayit[kut].values())
        print(f"  {kut}: somut değil {aralik([r['kahin_somut_degil'] for r in rs])}; desteksiz "
              f"{aralik([r['en_az_bir_motor_desteklemiyor'] for r in rs])}")
    print()
    print("Çoğunluk yanlış ve ortak hata: tanım | sınıf | yanılan motorlar -> çift (tohum aralığı; kaç tohumda)")
    for kut in sorted(kayit):
        rs = list(kayit[kut].values())
        anahtar = sorted({k for r in rs for k in r["tanim_yanlis"] if "|cogunluk_yanlis|" in k or "|ortak_hata|" in k})
        print(f"  == {kut}")
        for k in anahtar:
            ns = [r["tanim_yanlis"].get(k, 0) for r in rs]
            print(f"     {k:70s} {aralik(ns):>14s}  ({sum(1 for n in ns if n)}/{len(ns)})")
    if a.imza:
        print()
        print(f"İmza dökümü ({a.imza}):")
        for r in json.loads(Path(a.imza).read_text(encoding="utf-8")):
            print(f"  == {r['kutuphane']} (tohum {r['tohum']}; sınıf {r['sinif']})")
            for k, n in r.get("imza", {}).items():
                print(f"     {k:105s} {n:>7,}")
                for e in r["imza_ornek"][k][:1]:
                    print(f"         örnek: {e}")


if __name__ == "__main__":
    main()
