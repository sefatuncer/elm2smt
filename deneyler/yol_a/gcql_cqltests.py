"""Resmi cql-tests paketini üçüncü motor soyunda (google/cql, Go) koşar.

Her test tek kütüphaneye yazılır: "E" (test ifadesi) ve "O" (beklenen çıktı) iki ayrı tanım. Sınıflama
cql_tests_uyum.motor_sinifi ile aynı: invalid="true" testinde E çalışma zamanı hatası vermeli (ayrıştırma hatası da
hata sayılır, ayrıca raporlanır); öteki testlerde E ile O normal biçimde eşit olmalı. Motorun ayrıştıramadığı ya da
"unsupported expression" verdiği test "desteklenmiyor" sınıfına girer (kaldı sayılmaz, ayrı raporlanır).

Karşılaştırma iki kümede: 1.5.3 hedefli bütün testler ve çeviricinin alt kümesi (cql_tests_uyum.json'da
cevirici sınıfı gecti/kaldi olan 734 test; cqf-js 713, cql-execution 695 orada geçiyor).

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/gcql_cqltests.py --paket <cql-tests>/tests/cql
"""
from __future__ import annotations

import argparse
import collections
import json
import subprocess
import sys
import tempfile
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
from ceviri_dogrulama import GCQL, motor_surumu  # noqa: E402
from cql_tests_uyum import Karsilastirilamaz, esit, normal_motor, testleri_oku, uygulanir  # noqa: E402


DESTEK_YOK = ("unsupported expression", "could not resolve")  # işlenmemiş operatör ya da aşırı yükleme


def desteksiz(j):
    return isinstance(j, dict) and (j.get("t") == "DERLEME" or
                                    (j.get("t") == "HATA" and any(x in str(j.get("v")) for x in DESTEK_YOK)))


def sinif(t, r):
    if t["gecersiz"] == "semantic":
        return "anlamsal_test"
    if r.get("hata"):
        return "motor_hatasi"
    e = r["degerler"].get("E")
    if t["gecersiz"] == "true":
        if isinstance(e, dict) and e.get("t") == "HATA" and not desteksiz(e):
            return "gecti"
        if isinstance(e, dict) and e.get("t") == "DERLEME":
            return "gecti_ayristirma_hatasiyla"
        return "desteklenmiyor" if desteksiz(e) else "kaldi"
    o = r["degerler"].get("O")
    if desteksiz(e) or desteksiz(o):
        return "desteklenmiyor"
    if isinstance(o, dict) and o.get("t") in ("HATA", "DERLEME"):
        return "cikti_degerlendirilemedi"
    try:
        en, on = normal_motor(e), normal_motor(o)
    except Karsilastirilamaz:
        return "karsilastirilamadi"
    except ValueError:  # ör. Decimal "+Inf" / "NaN": float64 temsilinin ürettiği, CQL'de olmayan değer
        return "kaldi"
    if en in (("HATA",), ("MOTOR_HATASI",)):
        return "kaldi"
    return "gecti" if esit(en, on) else "kaldi"


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--paket", required=True)
    ap.add_argument("--uyum", default=str(SMT / "cevirici" / "testler" / "cql_tests_uyum.json"))
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "gcql_cqltests.json"))
    a = ap.parse_args()
    testler = testleri_oku(Path(a.paket))
    vakalar = []
    for t in testler:
        metin = f"library T version '1.0.0'\n\ndefine \"E\": {t['ifade']}\n"
        if t["cikti"] is not None and t["gecersiz"] is None:
            metin += f"\ndefine \"O\": {t['cikti']}\n"
        vakalar.append({"id": t["id"], "kaynaklar": {"T": metin}, "simdi": 1_780_315_200_000})
    bos = Path(tempfile.mkdtemp(prefix="gcql_bos_"))
    sonuc = {}
    for i in range(0, len(vakalar), 200):
        istek = {"dir": str(bos), "kutuphane": "T", "ifadeler": ["E", "O"], "vakalar": vakalar[i:i + 200]}
        p = subprocess.run([str(GCQL)], input=json.dumps(istek), capture_output=True, text=True, encoding="utf-8")
        if "@@SONUC@@" not in p.stdout:
            raise RuntimeError(p.stderr[-2000:])
        for r in json.loads(p.stdout.split("@@SONUC@@", 1)[1]):
            sonuc[r["id"]] = r
        print(f"  {min(i + 200, len(vakalar))}/{len(vakalar)}", file=sys.stderr, flush=True)
    bos.rmdir()

    uyum = {k["id"]: k for k in json.loads(Path(a.uyum).read_text(encoding="utf-8"))["kayitlar"]}
    kayit = []
    for t in testler:
        s = sinif(t, sonuc[t["id"]])
        u = uyum.get(t["id"], {})
        if u and (u.get("ad") != t["ad"] or u.get("grup") != t["grup"]):
            raise SystemExit(f"test kimliği uyuşmuyor: {t['id']}")
        kayit.append({"id": t["id"], "dosya": t["dosya"], "grup": t["grup"], "ad": t["ad"], "surum": t["surum"],
                      "surum_bitis": t["surum_bitis"], "gcql": s, "cevirici": u.get("cevirici"), "cqf": u.get("cqf"),
                      "cqljs": u.get("cqljs"), "E": sonuc[t["id"]]["degerler"].get("E"),
                      "O": sonuc[t["id"]]["degerler"].get("O")})
    ks = [k for k in kayit if uygulanir(k, (1, 5, 3))]
    alt = [k for k in ks if k["cevirici"] in ("gecti", "kaldi")]
    ozet = {"motor": motor_surumu("google-cql"), "tum_153": dict(collections.Counter(k["gcql"] for k in ks)),
            "alt_kume": {"test": len(alt), "gcql": dict(collections.Counter(k["gcql"] for k in alt)),
                         "cevirici_gecti": sum(k["cevirici"] == "gecti" for k in alt),
                         "cqf_gecti": sum(k["cqf"] == "gecti" for k in alt),
                         "cqljs_gecti": sum(k["cqljs"] == "gecti" for k in alt)}}
    Path(a.json).write_text(json.dumps({"ozet": ozet, "kayitlar": kayit}, ensure_ascii=False, indent=1),
                            encoding="utf-8")
    print(json.dumps(ozet, ensure_ascii=False, indent=1))
    print("\nAlt kümede google-cql'in kaldığı testler (ilk 60):")
    for k in [k for k in alt if k["gcql"] == "kaldi"][:60]:
        print(f"  {k['id']} {k['dosya']}/{k['grup']}/{k['ad']}: E={json.dumps(k['E'], ensure_ascii=False)[:90]} "
              f"O={json.dumps(k['O'], ensure_ascii=False)[:90]}")


if __name__ == "__main__":
    main()
