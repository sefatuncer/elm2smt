"""D15'in (Message 'Error' durmuyor) gerçek bir kütüphanede uçtan uca gösterimi.

WHO SMART HIV `HIVCommon.GetDurationInDays` bilinmeyen ya da eksik süre biriminde
`Message(1000, true, 'Undefined', 'Error', ...)` çağırır. Spesifikasyona göre değerlendirme hatayla durur
(Ek B, Message: "Error ... This is the only severity that stops evaluation"). cql-execution'da durmazsa yer tutucu
değer (1000 gün) reçetenin ilgili dönemine girer.

Vakalar (aynı hasta, tek MedicationRequest, authoredOn 2026-01-10, 30 günlük ilaç):
  K  kontrol: expectedSupplyDuration {value 30, unit 'days', system UCUM, code 'd'}
  E  kod yok: {value 30, unit 'days'} (okunur birim var, UCUM kodu yok; FHIR'da geçerli)
  S  standart dışı kod: {value 30, unit 'days', code 'day'}

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/d15_gosterim.py --pkg <paket dizini> [--beta <cql-execution dizini>]
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "derlem"))
from anlamsal_kapsam import cql_kaynaklari  # noqa: E402

ARAC = SMT / "cql2elm" / "cql_arac.mjs"
SIMDI_MS = 1_780_315_200_000  # 2026-06-01T12:00:00Z: 30 günlük reçetenin bitişinden 112 gün sonra
GOSTERIM = """library D15HIV version '0.1.0'
using FHIR version '4.0.1'
include FHIRHelpers version '4.0.1'
include HIVCommon called HC
context Patient
define "MR": First([MedicationRequest])
define "SureGun": HC.GetDurationInDays("MR".dispenseRequest.expectedSupplyDuration)
define "IlgiliDonem": HC."Prescription Relevant Period"("MR")
define "BugunKapsamda": Today() in HC."Prescription Relevant Period"("MR")
"""
CDC = """library D15CDC version '0.1.0'
using FHIR version '4.0.1'
include FHIRHelpers version '4.0.1'
include OpioidCDSCommon version '2022.1.0' called Common
include OpioidCDSRoutines version '2022.1.0' called R
context Patient
define "MR": First([MedicationRequest])
define "SureGun": Common.GetDurationInDays("MR".dispenseRequest.expectedSupplyDuration)
define "Akut": R."Is Acute Pain Prescription?"("MR")
define "Akut7": R."Acute Pain Prescription Greater Than 7 Days?"("MR")
define "Kronik": R."Is Subacute or Chronic Pain Using Expected Supply Duration"("MR")
"""


def bundle(sure):
    return {"resourceType": "Bundle", "type": "collection", "entry": [
        {"resource": {"resourceType": "Patient", "id": "p1", "birthDate": "1990-05-05"}},
        {"resource": {"resourceType": "MedicationRequest", "id": "mr1", "status": "active", "intent": "order",
                      "subject": {"reference": "Patient/p1"}, "authoredOn": "2026-01-10",
                      "dispenseRequest": {"expectedSupplyDuration": sure}}}]}


VAKALAR = {
    "K_kod_d": {"value": 30, "unit": "days", "system": "http://unitsofmeasure.org", "code": "d"},
    "E_kod_yok": {"value": 30, "unit": "days"},
    "S_kod_day": {"value": 30, "unit": "days", "code": "day"},
}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", required=True)
    ap.add_argument("--beta", default=None, help="cql-execution 4.0.0-beta.1 paket dizini (CQLJS_MODUL)")
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "d15_gosterim.json"))
    a = ap.parse_args()
    d = Path(tempfile.mkdtemp(prefix="d15_"))
    try:
        for k, v in cql_kaynaklari(str(Path(a.pkg) / "smart.who.int.hiv.tgz")):
            (d / f"{k}.cql").write_text(v, encoding="utf-8")
        for k, v in cql_kaynaklari(str(Path(a.pkg) / "fhir.cdc.opioid-cds-r4.tgz")):
            if k == "FHIRHelpers" or not (d / f"{k}.cql").exists():
                (d / f"{k}.cql").write_text(v, encoding="utf-8")
        (d / "D15HIV.cql").write_text(GOSTERIM, encoding="utf-8")
        (d / "D15CDC.cql").write_text(CDC, encoding="utf-8")
        gorevler = [("D15HIV", ["SureGun", "IlgiliDonem", "BugunKapsamda"], 30),
                    ("D15CDC", ["SureGun", "Akut", "Akut7", "Kronik"], 10)]
        sonuc = {}
        motorlar = [("cql-execution 3.3.2", {})]
        if a.beta:
            motorlar.append(("cql-execution 4.0.0-beta.1", {"CQLJS_MODUL": a.beta}))
        for (kutuphane, ifadeler, gun), (ad, ortam) in [(g, m) for g in gorevler for m in motorlar]:
            vakalar = [{"id": v, "kaynaklar": {}, "fhir": bundle({**s, "value": gun}), "simdi": SIMDI_MS}
                       for v, s in VAKALAR.items()]
            istek = {"dir": str(d), "kutuphane": kutuphane, "ifadeler": ifadeler, "vakalar": vakalar,
                     "motor": "cql-execution"}
            p = subprocess.run(["node", str(ARAC), "degerlendir"], input=json.dumps(istek), capture_output=True,
                               text=True, encoding="utf-8", cwd=ARAC.parent, env={**os.environ, "TZ": "UTC", **ortam})
            if "@@SONUC@@" not in p.stdout:
                raise RuntimeError(p.stderr[-3000:])
            sonuc[f"{kutuphane} | {ad}"] = json.loads(p.stdout.split("@@SONUC@@", 1)[1])
            for r in sonuc[f"{kutuphane} | {ad}"]:
                print(f"{kutuphane} {ad:28s} {r['id']:10s} hata={r['hata']}  " +
                      "  ".join(f"{k}={json.dumps(v, ensure_ascii=False)[:160]}" for k, v in r["degerler"].items()))
        Path(a.json).write_text(json.dumps({"vakalar": VAKALAR, "simdi_utc": "2026-06-01T12:00:00Z", "sonuc": sonuc},
                                           indent=1, ensure_ascii=False), encoding="utf-8")
    finally:
        shutil.rmtree(d, ignore_errors=True)


if __name__ == "__main__":
    main()
