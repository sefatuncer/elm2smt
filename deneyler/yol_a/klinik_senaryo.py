"""Klinik ağırlığı yüksek ve orta olan davranışların uçtan uca gösterimi: yayımlanmış WHO HIV ve CDC kütüphanelerinin
gösterge ve öneri çıktıları, sentetik FHIR kayıtlarıyla cql-execution'da.

Senaryolar (her biri kütüphanenin kendi çıktı tanımında):
  S1  WHO HIV.IND.4 (PrEP hacmi), "Measure Population": 30 günlük PrEP reçetesi. Süre birimi UCUM koduyla (K),
      yalnız okunur birimle (E; FHIR'da geçerli) ya da standart dışı kodla (S). Spesifikasyona göre E ve S'de
      değerlendirme Message 'Error' ile durmalı (motor ayrışması: hata iletisinde durmama).
  S2  CDC Öneri 6 (akut ağrıda 7 günden uzun opioid), "Is Recommendation Applicable?": 10 günlük opioid reçetesi,
      aynı üç süre biçimiyle.
  S3  WHO HIV.IND.21, "Time to start ART": tanıdan 3, 20, 60 ve 120 gün sonra başlanan tedavi. Kütüphane kusuru
      (farkın yönü ters), motordan bağımsız.
  S4  WHO HIV.B7 karar tablosu, "Report as HIV-negative": tek test, sonuç reaktif değil. Kütüphane kusuru
      (çıktıya hiç ulaşılamıyor), motordan bağımsız.

Her senaryo üç kez koşulur: cql-execution 3.3.2 olduğu gibi, 4.0.0-beta.1 olduğu gibi ve 3.3.2 'Error' önemli
Message'da duran dinleyiciyle (spesifikasyonun istediği davranış; motorun kendi ayarı değil). S3 ve S4 ayrıca
kütüphanenin tek satırlık düzeltilmiş kopyasıyla koşulur (DUZELTMELER; beklenen çıktıyı aynı motorla üretir).

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/klinik_senaryo.py --pkg <paket dizini> --beta <cql-execution 4 dizini>
Paketler: smart.who.int.hiv 1.0.0 ve fhir.cdc.opioid-cds-r4 2022.1.0 (packages.fhir.org).
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "derlem"))
from anlamsal_kapsam import cql_kaynaklari  # noqa: E402

ARAC = SMT / "cql2elm" / "cql_arac.mjs"
OYNAT = Path(__file__).resolve().parent / "klinik_oynat.mjs"
HIVCS = "http://smart.who.int/hiv/CodeSystem/HIVConcepts"
UCUM = "http://unitsofmeasure.org"
SURELER = {"K_ucum_d": {"unit": "days", "system": UCUM, "code": "d"},
           "E_kod_yok": {"unit": "days"},
           "S_kod_day": {"unit": "days", "code": "day"}}


def deger_kumeleri(tgzler):
    """ValueSet URL -> [[sistem, kod], ...]: genişletme varsa ondan, yoksa compose'dan (iç içe değer kümeleri ve
    paketteki CodeSystem'in bütün kavramları dahil)."""
    vs, cs = {}, {}
    for tgz in tgzler:
        with tarfile.open(tgz) as t:
            for m in t.getmembers():
                if not m.name.endswith(".json") or "/package/" not in f"/{m.name}":
                    continue
                try:
                    r = json.load(t.extractfile(m))
                except Exception:  # noqa: BLE001
                    continue
                if not isinstance(r, dict):
                    continue
                if r.get("resourceType") == "ValueSet" and r.get("url"):
                    vs[r["url"]] = r
                elif r.get("resourceType") == "CodeSystem" and r.get("url"):
                    def kavramlar(cc):
                        for c in cc or []:
                            yield c["code"]
                            yield from kavramlar(c.get("concept"))
                    cs[r["url"]] = list(kavramlar(r.get("concept")))

    def genislet(url, yol=()):
        r = vs.get(url)
        if r is None or url in yol:
            return set()
        if r.get("expansion", {}).get("contains"):
            def ic(cc):
                for c in cc or []:
                    if c.get("code"):
                        yield (c.get("system"), c["code"])
                    yield from ic(c.get("contains"))
            return set(ic(r["expansion"]["contains"]))
        out = set()
        for inc in r.get("compose", {}).get("include", []):
            if inc.get("concept"):
                out |= {(inc.get("system"), c["code"]) for c in inc["concept"]}
            elif inc.get("system") and not inc.get("filter") and not inc.get("valueSet"):
                out |= {(inc["system"], k) for k in cs.get(inc["system"], [])}
            for alt in inc.get("valueSet", []):
                out |= genislet(alt, yol + (url,))
        return out

    return {url: sorted([list(x) for x in genislet(url)]) for url in vs}


# Kütüphane kusurlarının tek satırlık düzeltmeleri (dosya: (eski, yeni, beklenen adet)); yalnız karşılaştırma koşusu.
_TEDAVI = 'start of "First HIV Treatment".effective.toInterval()'
_TANI = 'start of "First HIV Positive Condition".onset.toInterval()'
DUZELTMELER = {
    # S3: fark argümanları ters (tanı önce, tedavi sonra olmalı).
    "HIVElements.cql": (f"difference in days between {_TEDAVI} and {_TANI}",
                        f"difference in days between {_TANI} and {_TEDAVI}", 3),
    # S4: "Non-reactive result" sabit false; birinci testin sonucu reaktif değil kavramıyla karşılaştırılır.
    "HIVB7DTLogic.cql": ('define "Non-reactive result":\n  false',
                         'define "Non-reactive result":\n  exists("Assay 1 result" O where O.value ~ '
                         'Concepts."Non-reactive - HIV.B.DE96")', 1),
}


def kapanis_cevir(cqld, elmd, kokler):
    """Kök kütüphaneleri ve include kapanışını ELM'ye çevirir."""
    kutuphaneler, sira = set(), list(kokler)
    while sira:
        k = sira.pop()
        if k in kutuphaneler:
            continue
        kutuphaneler.add(k)
        for satir in (cqld / f"{k}.cql").read_text(encoding="utf-8").splitlines():
            parca = satir.strip().split()
            if len(parca) >= 2 and parca[0] == "include":
                sira.append(parca[1].strip('"'))
    p = subprocess.run(["node", str(ARAC), "cevir", "--dir", str(cqld), "--out", str(elmd), *sorted(kutuphaneler)],
                       capture_output=True, text=True, encoding="utf-8", cwd=ARAC.parent)
    if p.returncode != 0:
        raise RuntimeError(p.stderr[-3000:])


def hiv_hasta(dogum="1995-03-01", cinsiyet="female"):
    return {"resourceType": "Patient", "id": "p1", "birthDate": dogum, "gender": cinsiyet}


def paket(*kaynaklar):
    return {"resourceType": "Bundle", "type": "collection", "entry": [{"resource": r} for r in kaynaklar]}


def senaryolar(vs):
    isler = []
    # S1: HIV.IND.4
    vakalar = []
    for ad, sure in SURELER.items():
        mr = {"resourceType": "MedicationRequest", "id": "mr1", "status": "completed", "intent": "order",
              "subject": {"reference": "Patient/p1"}, "authoredOn": "2026-01-10",
              "medicationCodeableConcept": {"coding": [{"system": HIVCS, "code": "HIV.C.DE81"}]},
              "dispenseRequest": {"expectedSupplyDuration": {"value": 30, **sure}}}
        vakalar.append({"id": ad, "bundle": paket(hiv_hasta(), mr), "simdi": "2027-01-15T12:00:00.000Z"})
    isler.append({"ad": "S1", "kutuphane": "HIVIND4Logic", "ifadeler": ["Measure Population"],
                  "parametreler": {"Measurement Period": {"tip": "AralikDate", "low": "2026-01-01",
                                                          "high": "2026-12-31"}}, "vakalar": vakalar})
    # S2: CDC Öneri 6
    opioid = "http://fhir.org/guides/cdc/opioid-cds/ValueSet/opioid-analgesics-with-ambulatory-misuse-potential"
    uzun = "http://fhir.org/guides/cdc/opioid-cds/ValueSet/extended-release-opioid-with-ambulatory-misuse-potential"
    uzunlar = {tuple(x) for x in vs.get(uzun, [])}
    aday = [x for x in vs[opioid] if tuple(x) not in uzunlar]
    rx = next(x for x in aday if x[1] == "1049621") if any(x[1] == "1049621" for x in aday) else aday[0]
    topluluk = next(u for u in vs if u.endswith("/medicationrequest-category-community")
                    or u.endswith("/community")) if any(u.endswith("community") for u in vs) else None
    kat = vs[topluluk][0] if topluluk else ["http://terminology.hl7.org/CodeSystem/medicationrequest-category",
                                            "community"]
    vakalar = []
    for ad, sure in SURELER.items():
        mr = {"resourceType": "MedicationRequest", "id": "rx1", "status": "active", "intent": "order",
              "subject": {"reference": "Patient/p1"}, "authoredOn": "2026-06-01",
              "category": [{"coding": [{"system": kat[0], "code": kat[1]}]}],
              "medicationCodeableConcept": {"coding": [{"system": rx[0], "code": rx[1]}]},
              "dispenseRequest": {"expectedSupplyDuration": {"value": 10, **sure}}}
        vakalar.append({"id": ad, "bundle": paket({"resourceType": "Patient", "id": "p1", "birthDate": "1980-01-01",
                                                   "gender": "male"}),
                        "baglam_receteleri": [mr], "simdi": "2026-06-01T12:00:00.000Z"})
    isler.append({"ad": "S2", "kutuphane": "OpioidCDSREC06",
                  "ifadeler": ["Is Recommendation Applicable?",
                               "Patient Is Being Prescribed Opioid Analgesic with Ambulatory Misuse Potential for "
                               "Acute Pain", "Inclusion Criteria"],
                  "vakalar": vakalar, "rxnorm": rx, "kategori": kat})
    # S3: HIV.IND.21
    vakalar = []
    for gun, tarih in [(3, "2026-02-05"), (20, "2026-02-22"), (60, "2026-04-03"), (120, "2026-06-02")]:
        kosul = {"resourceType": "Condition", "id": "c1", "subject": {"reference": "Patient/p1"},
                 "clinicalStatus": {"coding": [{"system": "http://terminology.hl7.org/CodeSystem/condition-clinical",
                                                "code": "active"}]},
                 "category": [{"coding": [{"system": "http://terminology.hl7.org/CodeSystem/condition-category",
                                           "code": "encounter-diagnosis"}]}],
                 "code": {"coding": [{"system": HIVCS, "code": "HIV.B.DE116"}]}, "onsetDateTime": "2026-02-02"}
        ms = {"resourceType": "MedicationStatement", "id": "ms1", "status": "active",
              "subject": {"reference": "Patient/p1"}, "effectiveDateTime": tarih,
              "medicationCodeableConcept": {"text": "ART"},
              "reasonCode": [{"coding": [{"system": HIVCS, "code": "HIV.H.DE47"}]}]}
        vakalar.append({"id": f"gun_{gun}", "bundle": paket(hiv_hasta(), kosul, ms),
                        "simdi": "2027-01-15T12:00:00.000Z"})
    isler.append({"ad": "S3", "kutuphane": "HIVIND21Logic", "ifadeler": ["Time to start ART", "numerator"],
                  "parametreler": {"Measurement Period": {"tip": "AralikDate", "low": "2026-01-01",
                                                          "high": "2026-12-31"}}, "vakalar": vakalar})
    # S4: HIV.B7
    # Karar tablosu başvuru (encounter) kapsamlı: gözlem EncounterId parametresindeki başvuruya bağlanır.
    basvuru = {"resourceType": "Encounter", "id": "e1", "status": "finished", "subject": {"reference": "Patient/p1"},
               "class": {"system": "http://terminology.hl7.org/CodeSystem/v3-ActCode", "code": "AMB"},
               "period": {"start": "2026-05-20", "end": "2026-05-20"}}
    vakalar = []
    for ad, sonuc in [("test1_reaktif_degil", "HIV.B.DE96"), ("test1_reaktif", "HIV.B.DE95")]:
        gozlem = {"resourceType": "Observation", "id": "o1", "status": "final", "subject": {"reference": "Patient/p1"},
                  "encounter": {"reference": "Encounter/e1"},
                  "code": {"coding": [{"system": HIVCS, "code": "HIV.B.DE94"}]}, "effectiveDateTime": "2026-05-20",
                  "valueCodeableConcept": {"coding": [{"system": HIVCS, "code": sonuc}]}}
        vakalar.append({"id": ad, "bundle": paket(hiv_hasta(), basvuru, gozlem), "simdi": "2026-06-01T12:00:00.000Z"})
    isler.append({"ad": "S4", "kutuphane": "HIVB7DTLogic", "ifadeler": ["Report as HIV-negative", "Assay 1"],
                  "parametreler": {"EncounterId": {"tip": "String", "deger": "e1"}}, "vakalar": vakalar})
    return isler


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", required=True)
    ap.add_argument("--beta", default=None)
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "klinik_senaryo.json"))
    a = ap.parse_args()
    tgz = [str(Path(a.pkg) / "smart.who.int.hiv.tgz"), str(Path(a.pkg) / "fhir.cdc.opioid-cds-r4.tgz")]
    d = Path(tempfile.mkdtemp(prefix="klinik_"))
    try:
        cqld, elmd = d / "cql", d / "elm"
        cqld.mkdir()
        for k, v in cql_kaynaklari(tgz[0]):
            (cqld / f"{k}.cql").write_text(v, encoding="utf-8")
        for k, v in cql_kaynaklari(tgz[1]):
            if k == "FHIRHelpers" or not (cqld / f"{k}.cql").exists():
                (cqld / f"{k}.cql").write_text(v, encoding="utf-8")
        vs = deger_kumeleri(tgz)
        (d / "vs.json").write_text(json.dumps(vs), encoding="utf-8")
        isler = senaryolar(vs)
        kapanis_cevir(cqld, elmd, [i["kutuphane"] for i in isler])
        # Kütüphane kusurlarında karşılaştırma: tek satırlık düzeltmeli kopya (yalnız S3 ve S4 kütüphaneleri).
        cqld2, elmd2 = d / "cql_duzeltilmis", d / "elm_duzeltilmis"
        shutil.copytree(cqld, cqld2)
        for dosya, (eski_m, yeni_m, adet) in DUZELTMELER.items():
            m = (cqld2 / dosya).read_text(encoding="utf-8")
            if m.count(eski_m) != adet:
                raise RuntimeError(f"{dosya}: düzeltme kalıbı {m.count(eski_m)} kez bulundu, beklenen {adet}")
            (cqld2 / dosya).write_text(m.replace(eski_m, yeni_m), encoding="utf-8")
        isler2 = [i for i in isler if i["ad"] in ("S3", "S4")]
        kapanis_cevir(cqld2, elmd2, [i["kutuphane"] for i in isler2])
        (d / "is2.json").write_text(json.dumps({"isler": isler2}), encoding="utf-8")
        (d / "is.json").write_text(json.dumps({"isler": isler}), encoding="utf-8")
        kosular = [("cql-execution 3.3.2", {}, [], elmd, "is.json"),
                   ("cql-execution 3.3.2, Error iletisinde duran", {}, ["--dur"], elmd, "is.json"),
                   ("cql-execution 3.3.2, kütüphane düzeltilmiş", {}, [], elmd2, "is2.json")]
        if a.beta:
            kosular.insert(1, ("cql-execution 4.0.0-beta.1", {"CQLJS_MODUL": a.beta}, [], elmd, "is.json"))
        sonuc = {}
        for ad, ortam, ek, elm_dizini, is_dosyasi in kosular:
            p = subprocess.run(["node", str(OYNAT), "--kok", str(ARAC.parent), "--elm", str(elm_dizini), "--vs",
                                str(d / "vs.json"), "--is", str(d / is_dosyasi), *ek], capture_output=True,
                               text=True, encoding="utf-8", env={**os.environ, "TZ": "UTC", **ortam})
            if p.returncode != 0:
                raise RuntimeError(p.stderr[-3000:])
            sonuc[ad] = json.loads(p.stdout)
        for ad, r in sonuc.items():
            print(f"== {ad} ({r['surum']})")
            for s in r["sonuclar"]:
                for v in s["vakalar"]:
                    print(f"  {s['ad']} {s['kutuphane']:16s} {v['id']:20s} " + "  ".join(
                        f"{k[:38]}={json.dumps(x, ensure_ascii=False)[:90]}" for k, x in v["degerler"].items()))
        meta = [{k: i[k] for k in i if k not in ("vakalar",)} | {"vakalar": [
            {"id": v["id"], "simdi": v["simdi"], "bundle": v["bundle"], **({"baglam_receteleri": v["baglam_receteleri"]}
                                                                         if "baglam_receteleri" in v else {})}
            for v in i["vakalar"]]} for i in isler]
        Path(a.json).write_text(json.dumps({"senaryolar": meta, "duzeltmeler": DUZELTMELER, "sonuc": sonuc},
                                           indent=1, ensure_ascii=False),
                                encoding="utf-8")
    finally:
        shutil.rmtree(d, ignore_errors=True)


if __name__ == "__main__":
    main()
