"""Motorların CI'da kullandığı cql-tests kopyalarının güncel takımla karşılaştırılması.

Her motor resmi takımın bir kopyasını kendi deposunda tutuyor. Kopya ile güncel takım arasında test kümesi,
ifade ve beklenen sonuç (output ya da invalid="true") farkları sayılır. Karşılaştırma ham metinle yapılır
(boşluklar yok sayılır). Bu yüzden "beklenen sonucu farklı" sayısı gösterim farklarını da içerebilir (ör.
DateTime(2012, 10, 6) yerine @2012-10-06T); listeler elle okunmalıdır.

Kopyalar (1 Ara 2026):
  google      google/cql b9169cc, tests/spectests/third_party/cqltests (README: "ingested from cql-tests")
  cql-execution  cqframework/cql-execution master, test/spec-tests/xml (son değişiklik 42cb24ee, 2026-09-15;
              #353: "Update spec tests based on 2025-10-08 cql-tests source")
  cqf         cqframework/clinical_quality_language main, engine-fhir/src/jvmTest/resources/org/hl7/fhirpath/cql
              (son değişiklik 8301adc6, 2026-10-23)
Güncel takım: cqframework/cql-tests main 0a8f7d32 (2026-11-21), tests/cql.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/takim_kaymasi.py <güncel tests/cql> \\
      google <dizin> cql-execution <dizin> cqf <dizin> [--json ../deneyler/yol_a/takim_kaymasi.json]
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path


def oku(dizin):
    """(dosya, test adı) -> (ifade, invalid bayrağı, çıktılar)."""
    out = {}
    for f in sorted(Path(dizin).glob("*.xml")):
        for t in ET.parse(f).getroot().iter():
            if not t.tag.endswith("test") or t.get("name") is None:
                continue
            ex = next((c for c in t if c.tag.endswith("expression")), None)
            cikti = tuple(sorted(re.sub(r"\s+", "", c.text or "") for c in t if c.tag.endswith("output")))
            out[(f.name, t.get("name"))] = (re.sub(r"\s+", "", ex.text or "") if ex is not None else "",
                                           ex.get("invalid") if ex is not None else None, cikti)
    return out


def karsilastir(kopya, guncel):
    ortak = set(kopya) & set(guncel)
    return {
        "kopya": len(kopya), "guncel": len(guncel), "ortak": len(ortak),
        "yalniz_kopya": len(set(kopya) - set(guncel)), "yalniz_guncel": len(set(guncel) - set(kopya)),
        "ifade_farkli": len([k for k in ortak if kopya[k][0] != guncel[k][0]]),
        "beklenen_farkli": sorted(k[1] for k in ortak if kopya[k][1:] != guncel[k][1:]),
        "hata_bayragi_farkli": sorted(k[1] for k in ortak if kopya[k][1] != guncel[k][1]),
    }


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("guncel")
    ap.add_argument("kopyalar", nargs="+", help="ad dizin ad dizin ...")
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "takim_kaymasi.json"))
    a = ap.parse_args()
    guncel = oku(a.guncel)
    sonuc = {}
    for ad, dizin in zip(a.kopyalar[::2], a.kopyalar[1::2]):
        r = karsilastir(oku(dizin), guncel)
        sonuc[ad] = r
        print(f"{ad}: kopya {r['kopya']}, güncel {r['guncel']}, yalnız güncel {r['yalniz_guncel']}, yalnız kopya "
              f"{r['yalniz_kopya']}, ifadesi farklı {r['ifade_farkli']}, beklenen sonucu farklı "
              f"{len(r['beklenen_farkli'])} (hata bayrağı {len(r['hata_bayragi_farkli'])})")
        print("   ", ", ".join(r["beklenen_farkli"][:40]))
    adlar = list(sonuc)
    if len(adlar) > 1:
        ortak = set(sonuc[adlar[0]]["beklenen_farkli"])
        for ad in adlar[1:]:
            ortak &= set(sonuc[ad]["beklenen_farkli"])
        sonuc["hepsinde_eski"] = sorted(ortak)
        print("bütün kopyalarda eski:", ", ".join(sorted(ortak)))
    Path(a.json).write_text(json.dumps(sonuc, indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
