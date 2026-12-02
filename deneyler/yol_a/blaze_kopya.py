"""Blaze'in güncel cql-tests'te kaldığı testler, Blaze'in kendi CI'ında neden görünmüyor?

Blaze 1.14.0 CI'ında takımı Makefile'daki https://cql.hl7.org/tests.zip arşivinden alıyor (CQL 1.5.3 yayımının
arşivi; 1 Ara 2026'da indirilen dosya N1A arşiviyle bayt bayt aynı). Testler
modules/cql/test/blaze/cql_test.clj içinde dosya başına bir dışlama kümesiyle koşuluyor.

Her kalan test için durum:
  yok              testin adı Blaze'in kopyasında yok;
  dislanmis        kopyada var, Blaze'in dışlama kümesinde;
  beklenen_farkli  kopyada var, dışlanmamış, ama kopyadaki beklenen sonuç (ya da invalid bayrağı) güncelden farklı;
  var              kopyada aynı beklenenle var ve dışlanmamış: Blaze kendi CI'ında da kalmalı (beklenen: 0).
Karşılaştırma takim_kaymasi.oku ile (ham metin, boşluksuz).

Girdiler (indirilen dosyalar; güvenilmeyen veri, yalnız okunur):
  --guncel   cql-tests main 0a8f7d32 tests/cql
  --kopya    tests.zip'in açılmış hâli. Arşivdeki bir XML dosyası ElementTree ile ayrıştırılamıyor; 277. satırı
             silinmiş kopya kullanılır (takim_kaymasi_blaze.json ile aynı).
  --dislama  cql_test.clj (v1.14.0)
Çalıştırma (depo kökünden):
  smt/.venv/Scripts/python.exe -I -X utf8 deneyler/yol_a/blaze_kopya.py --guncel <dizin> --kopya <dizin> \\
      --dislama <cql_test.clj> [--json deneyler/yol_a/blaze_kopya.json]
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import sys
from pathlib import Path

YOL = Path(__file__).resolve().parent
sys.path.insert(0, str(YOL))
sys.path.insert(0, str(YOL.parents[1] / "smt" / "cevirici"))
from takim_kaymasi import oku  # noqa: E402
from cql_tests_uyum import uygulanir  # noqa: E402


def dislamalar(clj: str) -> dict:
    """dosya adı -> dışlanan test adları."""
    satirlar = [re.sub(r";.*$", "", s) for s in clj.splitlines()]
    metin = "\n".join(satirlar)
    out = {}
    for m in re.finditer(r'\(deftests\s+"[^"]+"\s+"cql-test/([^"]+)"\s*#\{(.*?)\}', metin, re.S):
        out[m.group(1)] = set(re.findall(r'"([^"]+)"', m.group(2)))
    return out


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--guncel", required=True)
    ap.add_argument("--kopya", required=True)
    ap.add_argument("--dislama", required=True)
    ap.add_argument("--sonuc", default=str(YOL / "blaze_cqltests.json"))
    ap.add_argument("--json", default=str(YOL / "blaze_kopya.json"))
    a = ap.parse_args()
    guncel, kopya = oku(a.guncel), oku(a.kopya)
    dis = dislamalar(Path(a.dislama).read_text(encoding="utf-8"))
    kayitlar = json.loads(Path(a.sonuc).read_text(encoding="utf-8"))["kayitlar"]
    sonuc = {"dislama_sayisi": sum(len(v) for v in dis.values()), "kopya_test": len(kopya)}
    # blaze_cqltests.py ile aynı kümeler: 1.5.3'te geçerli testler; alt küme = kâhinin karar verdiği testler
    for kume, secici in (("alt_kume", lambda r: uygulanir(r, (1, 5, 3)) and r["cevirici"] in ("gecti", "kaldi")),
                         ("tum", lambda r: uygulanir(r, (1, 5, 3)))):
        sayac, liste = collections.Counter(), {}
        for r in kayitlar:
            if r.get("blaze") != "kaldi" or not secici(r):
                continue
            anahtar = (r["dosya"] + ".xml", r["ad"])
            if anahtar not in guncel:
                durum = "guncelde_yok"  # olmamalı
            elif anahtar not in kopya:
                durum = "yok"
            elif r["ad"] in dis.get(r["dosya"] + ".xml", set()):
                durum = "dislanmis"
            elif kopya[anahtar][1:] != guncel[anahtar][1:]:
                durum = "beklenen_farkli"
            else:
                durum = "var"
            sayac[durum] += 1
            liste.setdefault(durum, []).append(r["ad"])
        sonuc[kume] = {"kalan": sum(sayac.values()), "durum": dict(sayac), "testler": liste}
        print(f"{kume}: kalan {sum(sayac.values())}; " + ", ".join(f"{k} {v}" for k, v in sayac.most_common()))
        for k in ("beklenen_farkli", "var", "guncelde_yok"):
            if k in liste:
                print(f"   {k}: {', '.join(liste[k])}")
    print(f"dışlama kümesindeki ad: {sonuc['dislama_sayisi']}; kopyadaki test: {sonuc['kopya_test']}")
    Path(a.json).write_text(json.dumps(sonuc, indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
