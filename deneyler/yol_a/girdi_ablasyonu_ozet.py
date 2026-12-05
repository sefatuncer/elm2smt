"""girdi_ablasyonu.py çıktılarının tohumlar üzerinden özeti: kütüphane, motor ve desen başına her kaynağın bulduğu
tanım-vektör çifti sayısının en küçük–en büyük değeri; ayrıca hangi kaynağın deseni hiçbir tohumda bulmadığı.

Kullanım: python -I -X utf8 girdi_ablasyonu_ozet.py <dizin> [--json OZET.json]
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

KAYNAKLAR = ["sinir", "cozucu", "aday_rastgele", "saf_gercekci", "saf_tam", "sabit_test"]
SIRA = ["OpT0", "OpT0b", "OpT1", "OpT2", "OpT3", "OpT4"]


def aralik(xs):
    lo, hi = min(xs), max(xs)
    return f"{lo:,}".replace(",", ".") if lo == hi else f"{lo:,}–{hi:,}".replace(",", ".")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("dizin")
    ap.add_argument("--json", default=None)
    a = ap.parse_args()
    kosular = defaultdict(dict)  # kut -> tohum -> sonuç
    for yol in sorted(Path(a.dizin).glob("OpT*_t*.json")):
        m = re.fullmatch(r"(OpT\w+?)_t(\d+)\.json", yol.name)
        if not m:  # ör. OpT4_t5_ilk.json (desen eklenmeden önceki ilk koşu); --ilk ile ayrıca özetlenir
            continue
        kosular[m.group(1)][int(m.group(2))] = json.loads(yol.read_text(encoding="utf-8"))
    ozet = {}
    for kut in sorted(kosular, key=lambda k: SIRA.index(k) if k in SIRA else 99):
        tohumlar = sorted(kosular[kut])
        rs = [kosular[kut][t] for t in tohumlar]
        print(f"\n### {kut} (tohumlar {tohumlar}; vaka {aralik([r['vaka'] for r in rs])}, tanım {rs[0]['tanim']})")
        motorlar = list(rs[0]["tespit"])
        ozet[kut] = {"tohumlar": tohumlar, "motorlar": {}}
        for mo in motorlar:
            butce = {k: [r["tanim_vektor_cifti"][mo].get(k, 0) for r in rs] for k in KAYNAKLAR}
            atl = {k: [r["atlanan_vektor"][mo].get(k, 0) for r in rs] for k in KAYNAKLAR}
            print(f"\n{mo} | bütçe: " + ", ".join(f"{k} {aralik(v)}" for k, v in butce.items() if any(v)))
            if any(any(v) for v in atl.values()):
                print(f"  atlanan vektör: " + ", ".join(f"{k} {aralik(v)}" for k, v in atl.items() if any(v)))
            desenler = sorted({d for r in rs for d in r["tespit"][mo]})
            print("| Desen | " + " | ".join(KAYNAKLAR) + " |")
            print("|---|" + "---:|" * len(KAYNAKLAR))
            md = {}
            for d in desenler:
                hucre = {k: [r["tespit"][mo].get(d, {}).get(k, 0) for r in rs] for k in KAYNAKLAR}
                tanimlar = {k: sorted({t for r in rs for t in r["tanim_tespit"][mo].get(d, {}).get(k, [])})
                            for k in KAYNAKLAR}
                md[d] = {"cift": hucre, "tanimlar": tanimlar}
                print(f"| {d} | " + " | ".join(aralik(v) if any(v) else "0" for v in hucre.values()) + " |")
            ozet[kut]["motorlar"][mo] = {"butce": butce, "atlanan": atl, "desen": md}
    if a.json:
        Path(a.json).write_text(json.dumps(ozet, indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
