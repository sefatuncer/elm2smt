"""google/cql (Go) yayımlanmış karar desteği kütüphanelerini ayrıştırabiliyor mu?

Her kütüphane için motor, include kapanışıyla birlikte ayrıştırılır (FHIRHelpers yerine motorun kendi FHIRHelpers
4.0.1'i). Veri sağlanmaz: ayrıştırma başarılıysa değerlendirme veri eksikliğinden düşebilir, bu "ayrıştı" sayılır.
Ayrıştırma hatası iletisi sınıflanır (ilk satırdaki ana neden).

Çalıştırma (smt/ dizininden): .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/gcql_derlem.py --pkg <paket dizini>
"""
import argparse
import collections
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
sys.path.insert(0, str(SMT / "derlem"))
from ceviri_dogrulama import GCQL, motor_surumu  # noqa: E402
from anlamsal_kapsam import cql_kaynaklari  # noqa: E402

PAKETLER = {"CDC": "fhir.cdc.opioid-cds-r4.tgz", "WHO-Imm": "smart.who.int.immunizations.tgz",
            "WHO-HIV": "smart.who.int.hiv.tgz"}


def neden(ileti: str) -> str:
    i = re.sub(r"\s+", " ", ileti)
    for kalip, ad in [(r"could not resolve|could not find|no matching overload|did not match any overload", "aşırı yükleme/çözümleme"),
                      (r"unsupported|not supported|not yet supported|unimplemented", "desteklenmeyen yapı"),
                      (r"version", "sürüm/include"), (r"syntax|mismatched input|extraneous input|no viable", "sözdizimi"),
                      (r"modelinfo|model info|type .* not found|unknown type", "veri modeli/tip")]:
        if re.search(kalip, i, re.I):
            return ad
    return "diğer"


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", required=True)
    a = ap.parse_args()
    rapor = {"motor": motor_surumu("google-cql"), "paketler": {}}
    for ad, dosya in PAKETLER.items():
        d = Path(tempfile.mkdtemp(prefix="gcql_derlem_"))
        try:
            adlar = []
            for k, v in cql_kaynaklari(str(Path(a.pkg) / dosya)):
                if k == "FHIRHelpers":
                    continue
                (d / f"{k}.cql").write_text(v, encoding="utf-8")
                adlar.append(k)
            sonuc = {}
            for k in adlar:
                istek = {"dir": str(d), "kutuphane": k, "ifadeler": ["__yok__"], "vakalar": [{"id": k, "kaynaklar": {}}]}
                p = subprocess.run([str(GCQL)], input=json.dumps(istek), capture_output=True, text=True, encoding="utf-8")
                if "@@SONUC@@" not in p.stdout:
                    sonuc[k] = {"durum": "motor_coktu", "ileti": p.stderr[-300:]}
                    continue
                r = json.loads(p.stdout.split("@@SONUC@@", 1)[1])[0]
                x = r["degerler"].get("__yok__") or {}
                if r.get("hata"):
                    sonuc[k] = {"durum": "kutuphane_bulunamadi", "ileti": r["hata"][:300]}
                elif x.get("t") == "DERLEME":
                    sonuc[k] = {"durum": "ayristirilamadi", "neden": neden(x.get("v", "")), "ileti": x.get("v", "")[:300]}
                else:
                    sonuc[k] = {"durum": "ayristi"}
            c = collections.Counter(s["durum"] for s in sonuc.values())
            n = collections.Counter(s.get("neden") for s in sonuc.values() if s["durum"] == "ayristirilamadi")
            rapor["paketler"][ad] = {"kutuphane": len(adlar), "durum": dict(c), "neden": dict(n), "kutuphaneler": sonuc}
            print(f"{ad}: {len(adlar)} kütüphane | {dict(c)} | nedenler {dict(n)}")
            for k, s in list(sonuc.items()):
                if s["durum"] != "ayristi":
                    print(f"   {k}: {s.get('neden', s['durum'])}: {s['ileti'][:170]}")
                    break
        finally:
            shutil.rmtree(d, ignore_errors=True)
    Path(Path(__file__).resolve().parent / "gcql_derlem.json").write_text(
        json.dumps(rapor, indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
