"""Ayrışmaları açığa çıkaran resmi testlerin, toplulukça yayımlanan motor sonuçlarındaki durumu.

Kaynak: github.com/cqframework/cql-tests-results (results/*.json; cql-tests-runner biçimi). Herkese açık veri.
Amaç: D1–D15'in bizim koşmadığımız motorlarda (Java cqf 4.9.0, FHIR4DS) da görülüp görülmediği; ayrıca her motorun
resmi takımdaki genel başarısı. Motor soyu sonuç dosyasındaki `cqlEngine` alanından okunur.

Çalıştırma: python -I -X utf8 topluluk_sonuclari.py --dizin <indirilen sonuç dosyaları>
"""
import argparse
import json
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gorunurluk import AYRISMALAR  # noqa: E402

DOSYALAR = {
    "cqf Java 4.9.0": "latest-cqf-java-results.json",
    "cql-execution 4.0.0-beta.1": "latest-cqf-javascript-results.json",
    "Firely sunucusu (Java motoru)": "latest-firely-results.json",
    "Cozeva (Java motoru)": "latest-cozeva-results.json",
    "FHIR4DS 0.0.16 (DuckDB/C++)": "202609211143_results.json",
}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--dizin", required=True)
    a = ap.parse_args()
    motorlar, ozet = {}, {}
    for ad, f in DOSYALAR.items():
        j = json.loads((Path(a.dizin) / f).read_text(encoding="utf-8"))
        motorlar[ad] = {r["testName"]: r for r in j["results"]}
        c = Counter(r["testStatus"] for r in j["results"])
        ozet[ad] = {"motor": j["cqlengine"].get("cqlEngine"), "surum": j["cqlengine"].get("cqlEngineVersion"),
                    "tarih": j.get("testsRunDateTime", "")[:10], "durum": dict(c)}
        print(f"{ad}: {ozet[ad]['motor']} {ozet[ad]['surum']} ({ozet[ad]['tarih']}) {dict(c)}")
    tablo = []
    print()
    for d, _, _, testler in AYRISMALAR:
        for t in testler:
            satir = {"ayrisma": d, "test": t}
            for ad, m in motorlar.items():
                r = m.get(t)
                satir[ad] = None if r is None else (r["testStatus"] + ("" if r["testStatus"] == "pass" else
                                                                         f" (gerçek: {str(r.get('actual'))[:40]})"))
            tablo.append(satir)
            print(f"{d:4s} {t:42s} " + " | ".join(f"{ad.split(' ')[0]}:{satir[ad]}" for ad in motorlar))
    Path(Path(__file__).resolve().parent / "topluluk_sonuclari.json").write_text(
        json.dumps({"kaynak": "github.com/cqframework/cql-tests-results", "motorlar": ozet, "tablo": tablo},
                   indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
