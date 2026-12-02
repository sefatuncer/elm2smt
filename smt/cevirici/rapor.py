"""Çeviri doğrulaması JSON sonuçlarından Markdown özet tablosu üretir (sayılar elle kopyalanmaz).

Çalıştırma (smt/ dizininden): .venv/Scripts/python.exe -I -X utf8 cevirici/rapor.py
"""

import json
import sys
from pathlib import Path

KOK = Path(__file__).resolve().parent / "testler"


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    print("| Kütüphane | Motor | Uyum kipi | Vaka | Tanım | Karşılaştırma | Uyuşmazlık | Türler | Motorun hata verdiği vaka |")
    print("|---|---|---|---:|---:|---:|---:|---|---:|")
    ayrinti = []
    for f in sorted(KOK.glob("dogrulama_sonucu_*.json")):
        for r in json.loads(f.read_text(encoding="utf-8")):
            tanimlar = r["tanimlar"]
            toplam = sum(x["vektor"] for x in tanimlar.values())
            hata = sum(x["uyusmazlik"] for x in tanimlar.values())
            turler = {}
            for x in tanimlar.values():
                for t, n in x.get("tur", {}).items():
                    turler[t] = turler.get(t, 0) + n
            mhata = sum(x.get("hata_vakasi", 0) for x in tanimlar.values())
            tur_s = ", ".join(f"{t}: {n}" for t, n in sorted(turler.items())) or "-"
            motor = f"{r.get('motor', 'cqf-js')} {r.get('motor_surumu', '')}".strip()
            print(f"| {r['kutuphane']} | {motor} | {r['uyum']} | {r['vaka_sayisi']} | {len(tanimlar)} | "
                  f"{toplam} | {hata} | {tur_s} | {mhata} |")
            for ad, x in tanimlar.items():
                if x["uyusmazlik"]:
                    ayrinti.append((r['kutuphane'], motor, r['uyum'], ad, x["uyusmazlik"], x.get("tur", {})))
            if r.get("alt_kume_disi"):
                ayrinti.append((r['kutuphane'], r.get('motor'), r['uyum'], "ALT KÜME DIŞI", len(r["alt_kume_disi"]), r["alt_kume_disi"]))
    if ayrinti:
        print("\n| Kütüphane | Motor | Kip | Tanım | Uyuşmazlık | Türler |")
        print("|---|---|---|---|---:|---|")
        for k, m, u, ad, n, t in ayrinti:
            print(f"| {k} | {m} | {u} | {ad} | {n} | {t} |")


if __name__ == "__main__":
    main()
