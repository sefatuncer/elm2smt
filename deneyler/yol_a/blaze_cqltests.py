"""Resmi cql-tests takımını dördüncü soyda, Blaze'de (Clojure) koşar.

Blaze'in `$cql` işlemi tek ifade alır; takımın testleri de tek ifadedir. Test ifadesi (E) olduğu gibi gönderilir.
Beklenen çıktı (O) Blaze'de değerlendirilmez. Onun yerine cql_tests_uyum.json'daki cqf-js değerlendirmesi
(literalin normal biçimi) kullanılır.

Blaze 1.14.0'ın `$cql` yanıtı Boolean, Decimal, DateTime, Time ve Quantity sonuçlarını değersiz bir `return` olarak
verir. Bu durumda `ToString(E)` ayrıca değerlendirilir ve dize, beklenen çıktının tipine göre çözülür:
  - Boolean, Decimal: tam karşılaştırma; Quantity: değer tam, birim yalnız aynı yazıldıysa (Blaze ToString birimi
    UCUM yazım biçimine çeviriyor; değer aynı, birim farklı yazılmışsa "karsilastirilamadi");
  - DateTime ve Time: Blaze'in ToString çıktısı ofseti ve hassasiyeti kaybeder → "karsilastirilamadi".
Liste, aralık ve demet sonuçları da "karsilastirilamadi" sayılır (aralığın kapalılık bilgisi yanıtta yok).

Sınıflar cql_tests_uyum / gcql_cqltests ile aynı: gecti, kaldi, desteklenmiyor ("Unsupported ELM expression" ya da
çeviri hatası), gecti_ayristirma_hatasiyla (invalid="true" testinde çeviri hatası), karsilastirilamadi.

Çalıştırma (smt/ dizininden; Blaze çalışırken):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/blaze_cqltests.py [--blaze http://localhost:8081/fhir]
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
sys.path.insert(0, str(SMT / "blaze"))
import blaze_motor as bm  # noqa: E402
from cql_tests_uyum import Karsilastirilamaz, esit, normal_motor, uygulanir  # noqa: E402

SKALER = {"Boolean", "Integer", "Long", "Decimal", "String", "Date", "Quantity"}


def tur(kod, yanit):
    """Blaze yanıtı -> ('HATA', diag) | ('DESTEK', diag) | ('CEVIRI', diag) | ('NULL',) | ('DEGERSIZ',) |
    ('DEGER', json) | ('COKLU',) | ('GECERSIZ_JSON',)"""
    if isinstance(yanit, dict) and yanit.get("resourceType") == "_GECERSIZ_JSON":
        return ("GECERSIZ_JSON",)
    if isinstance(yanit, dict) and yanit.get("resourceType") == "OperationOutcome":
        diag = "; ".join(str(i.get("diagnostics", i.get("code"))) for i in yanit.get("issue", []))
        if diag.startswith("Unsupported"):
            return ("DESTEK", diag)
        if bm.CEVIRI_HATASI.search(diag) and "Invalid interval" not in diag:
            return ("CEVIRI", diag)
        return ("HATA", diag)
    if kod != 200 or not isinstance(yanit, dict):
        return ("DESTEK", f"HTTP {kod}")
    ps = [p for p in yanit.get("parameter", []) if p.get("name") == "return"]
    if not ps:
        return ("NULL",)
    if len(ps) > 1 or "part" in ps[0]:
        return ("COKLU",)
    p = ps[0]
    if "valueInteger" in p:
        return ("DEGER", {"t": "Integer", "v": p["valueInteger"]})
    if "valueDate" in p:
        return ("DEGER", {"t": "Date", "v": "@" + p["valueDate"]})
    if "valueString" in p:
        return ("DEGER", {"t": "String", "v": p["valueString"]})
    if len(p) == 1:
        return ("DEGERSIZ",)
    return ("DEGER", {"t": "?", "v": json.dumps(p)})


def dize_coz(s: str, tip: str):
    if tip == "Boolean":
        return {"t": "Boolean", "v": s == "true"} if s in ("true", "false") else {"t": "?", "v": s}
    if tip == "Decimal":
        return {"t": "Decimal", "v": s}
    if tip == "Quantity":
        m = re.fullmatch(r"(-?[\d.]+(?:E-?\d+)?)\s*'(.*)'", s)
        return {"t": "Quantity", "v": m.group(1), "u": m.group(2)} if m else {"t": "?", "v": s}
    return None


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--blaze", default="http://localhost:8081/fhir")
    ap.add_argument("--uyum", default=str(SMT / "cevirici" / "testler" / "cql_tests_uyum.json"))
    ap.add_argument("--gcql", default=str(Path(__file__).resolve().parent / "gcql_cqltests.json"))
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "blaze_cqltests.json"))
    a = ap.parse_args()
    kayitlar = json.loads(Path(a.uyum).read_text(encoding="utf-8"))["kayitlar"]
    gcql = {k["id"]: k["gcql"] for k in json.loads(Path(a.gcql).read_text(encoding="utf-8"))["kayitlar"]} \
        if Path(a.gcql).exists() else {}
    ist = bm.Istemci(a.blaze)

    def degerlendir(ifade):
        return tur(*ist.cql(ifade))

    ifadeler = sorted({k["ifade"] for k in kayitlar if k["ifade"]})
    with ThreadPoolExecutor(12) as h:
        ham = dict(zip(ifadeler, h.map(degerlendir, ifadeler)))
    degersiz = sorted({e for e, r in ham.items() if r[0] == "DEGERSIZ"})
    with ThreadPoolExecutor(12) as h:
        ts = dict(zip(degersiz, h.map(lambda e: degerlendir(f"ToString({e})"), degersiz)))

    sonuc = []
    for k in kayitlar:
        e = ham.get(k["ifade"], ("DESTEK", "ifade yok"))
        if k["gecersiz"] == "semantic":
            s = "anlamsal_test"
        elif k["gecersiz"] == "true":
            s = {"HATA": "gecti", "CEVIRI": "gecti_ayristirma_hatasiyla", "DESTEK": "desteklenmiyor"}.get(e[0], "kaldi")
        else:
            o = (k["ham"].get("cqf") or {}).get("O")
            otip = o.get("t") if isinstance(o, dict) else None
            if e[0] in ("DESTEK", "CEVIRI"):
                s = "desteklenmiyor"
            elif e[0] == "HATA":
                s = "kaldi"
            elif e[0] == "GECERSIZ_JSON":
                s = "kaldi_gecersiz_json"
            elif otip is not None and otip not in SKALER:
                s = "karsilastirilamadi"
            elif e[0] == "COKLU":
                s = "kaldi" if otip is None else "karsilastirilamadi"
            else:
                if e[0] == "NULL":
                    ej = None
                elif e[0] == "DEGER":
                    ej = e[1]
                else:  # DEGERSIZ: ToString ile
                    t2 = ts[k["ifade"]]
                    if otip in ("DateTime", "Time") or otip is None and t2[0] == "DEGER":
                        ej = "KARSILASTIRILAMAZ" if otip in ("DateTime", "Time") else {"t": "?", "v": t2[1]["v"]}
                    elif t2[0] == "DEGER" and t2[1]["t"] == "String":
                        ej = dize_coz(t2[1]["v"], otip) or "KARSILASTIRILAMAZ"
                    else:
                        ej = "KARSILASTIRILAMAZ"
                if ej == "KARSILASTIRILAMAZ":
                    s = "karsilastirilamadi"
                else:
                    try:
                        s = "gecti" if esit(normal_motor(ej), normal_motor(o)) else "kaldi"
                        if (s == "kaldi" and otip == "Quantity" and ej.get("t") == "Quantity"
                                and Fraction(ej["v"]) == Fraction(str(o["v"])) and ej.get("u") != o.get("u")):
                            # Blaze ToString(Quantity) birimi UCUM yazım biçimine çeviriyor ('g/cm3' -> 'g/cm³',
                            # '[lb_av]' -> 'lb'); değer aynı. Okuma yöntemi birimi ayırt edemiyor.
                            s = "karsilastirilamadi"
                    except (Karsilastirilamaz, KeyError, TypeError):
                        s = "karsilastirilamadi"
                    except ValueError:
                        s = "kaldi"
        sonuc.append({"id": k["id"], "dosya": k["dosya"], "grup": k["grup"], "ad": k["ad"], "ifade": k["ifade"],
                      "surum": k["surum"], "surum_bitis": k["surum_bitis"], "blaze": s, "cevirici": k["cevirici"],
                      "cqf": k["cqf"], "cqljs": k["cqljs"], "gcql": gcql.get(k["id"]),
                      "E_ham": list(e), "E_tostring": list(ts.get(k["ifade"], ())) or None,
                      "O": (k["ham"].get("cqf") or {}).get("O")})
    ks = [k for k in sonuc if uygulanir(k, (1, 5, 3))]
    alt = [k for k in ks if k["cevirici"] in ("gecti", "kaldi")]
    ozet = {"motor": bm.surum(a.blaze), "tum_153": dict(collections.Counter(k["blaze"] for k in ks)),
            "alt_kume": {"test": len(alt), "blaze": dict(collections.Counter(k["blaze"] for k in alt)),
                         "cevirici_gecti": sum(k["cevirici"] == "gecti" for k in alt),
                         "cqf_gecti": sum(k["cqf"] == "gecti" for k in alt),
                         "cqljs_gecti": sum(k["cqljs"] == "gecti" for k in alt),
                         "gcql_gecti": sum(k["gcql"] == "gecti" for k in alt)}}
    Path(a.json).write_text(json.dumps({"ozet": ozet, "kayitlar": sonuc}, ensure_ascii=True, indent=1), encoding="utf-8")
    print(json.dumps(ozet, ensure_ascii=False, indent=1))
    print("\nAlt kümede Blaze'in kaldığı testler:")
    for k in [k for k in alt if k["blaze"].startswith("kaldi")]:
        print(f"  {k['id']} {k['grup']}/{k['ad']}: {k['ifade'][:70]!r} E={k['E_ham']!s:.70} TS={k['E_tostring']!s:.60} "
              f"O={json.dumps(k['O'], ensure_ascii=False)[:60]}")


if __name__ == "__main__":
    main()
