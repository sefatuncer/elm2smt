"""Motor smoke testi: ifadeler.json'daki tek ifadeleri motorlarda çalıştırır ve spesifikasyonla karşılaştırır.

Kipler:
  --sunucu AD=URL   FHIR sunucusunun sistem düzeyi `$cql` işlemi (ör. blaze=http://localhost:8081/fhir,
                    hapi=http://localhost:8080/fhir). Önce /metadata okunur ve ilan edilen işlemler raporlanır.
  --yerel           smt/cql2elm/ altındaki JS motorları (cqf-js 5.8.0, cql-execution 3.3.2); Node gerekir.

Yalnız Python standart kitaplığı kullanır. Çıktı: --cikti JSON (varsayılan smoke_sonuc.json) ve özet tablo.

Değersiz `return` (Blaze 1.14.0, samply/blaze#4364): Blaze'in `$cql` yanıtı Boolean, Decimal, DateTime, Time ve
Quantity sonuçlarını değeri olmayan bir `return` parametresi olarak verir. Bu durumda ifade `ToString(...)` ile yeniden
sorulur ve dize çözülür; tabloda değerin yanında `(ToString)` yazar. Okunamazsa sonuç DEGERSIZ sayılır ve
karşılaştırılmaz (önceki sürüm bunu null sayıyordu).
Örnek (masaüstü):
  docker compose up -d
  python smoke/smoke.py --sunucu blaze=http://localhost:8081/fhir --sunucu hapi=http://localhost:8080/fhir --yerel
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path

KOK = Path(__file__).resolve().parent
ARAC = KOK.parents[1] / "smt" / "cql2elm" / "cql_arac.mjs"


def _istek(url, veri=None, zaman_asimi=60):
    baslik = {"Accept": "application/fhir+json"}
    if veri is not None:
        baslik["Content-Type"] = "application/fhir+json"
        veri = json.dumps(veri).encode("utf-8")
    req = urllib.request.Request(url, data=veri, headers=baslik, method="POST" if veri is not None else "GET")
    try:
        with urllib.request.urlopen(req, timeout=zaman_asimi) as r:
            return r.status, json.loads(r.read().decode("utf-8") or "null")
    except urllib.error.HTTPError as e:
        govde = e.read().decode("utf-8", "replace")
        try:
            return e.code, json.loads(govde)
        except ValueError:
            return e.code, {"metin": govde[:500]}


def bekle(taban, sure_s=300):
    t0 = time.time()
    while time.time() - t0 < sure_s:
        try:
            kod, _ = _istek(taban + "/metadata", zaman_asimi=10)
            if kod == 200:
                return True
        except (urllib.error.URLError, OSError):
            pass
        time.sleep(5)
    return False


def islemler(taban):
    """CapabilityStatement'ta ilan edilen işlem adları (sistem ve kaynak düzeyi)."""
    _, cs = _istek(taban + "/metadata")
    adlar = set()
    for rest in (cs or {}).get("rest", []):
        adlar |= {o.get("name") for o in rest.get("operation", [])}
        for r in rest.get("resource", []):
            adlar |= {f"{r.get('type')}/{o.get('name')}" for o in r.get("operation", [])}
    return sorted(a for a in adlar if a)


def _fhir_deger(p):
    """Parameters.parameter[name=return] değerini sade Python değerine çevir."""
    for k, v in p.items():
        if k.startswith("value"):
            return v
    if "resource" in p:
        return {"kaynak": p["resource"].get("resourceType")}
    if "part" in p:
        return {q.get("name"): _fhir_deger(q) for q in p["part"]}
    return None


def _degersiz(p):
    return not any(k.startswith("value") for k in p) and "resource" not in p and "part" not in p


def _null_gerekce(p):
    """Değeri yok, ama `_valueX` öğesinde data-absent-reason uzantısı var: sunucu sonucu açıkça null bildiriyor."""
    return _degersiz(p) and any(
        k.startswith("_value") and any(e.get("url", "").endswith("/data-absent-reason") for e in (v or {}).get("extension", []))
        for k, v in p.items())


def _metin_coz(s):
    if s in ("true", "false"):
        return s == "true"
    for f in (int, float):
        try:
            return f(s)
        except ValueError:
            pass
    return s


def sunucuda(taban, ifade, _tostring=False):
    kod, yanit = _istek(taban + "/$cql", {"resourceType": "Parameters",
                                          "parameter": [{"name": "expression", "valueString": ifade}]})
    if kod in (404, 405, 501):  # işlem yok: CQL çalışma zamanı hatası sayılmaz
        return {"t": "ISLEM_YOK", "http": kod, "v": json.dumps(yanit, ensure_ascii=False)[:300]}
    if kod != 200:
        return {"t": "HATA", "http": kod, "v": json.dumps(yanit, ensure_ascii=False)[:300]}
    tum = (yanit or {}).get("parameter", [])
    # Hata herhangi bir adlı parametrede OperationOutcome olarak gelebilir (HAPI: "evaluation error").
    hatalar = [p for p in tum if p.get("resource", {}).get("resourceType") == "OperationOutcome"
               and any(i.get("severity") in ("error", "fatal") for i in p["resource"].get("issue", []))]
    if hatalar:
        return {"t": "HATA", "http": kod, "v": json.dumps(hatalar, ensure_ascii=False)[:300]}
    params = [p for p in tum if p.get("name") == "return"]
    if not params:
        return {"t": "DEGER", "v": None, "ham": yanit}
    if len(params) > 1:
        return {"t": "DEGER", "v": [_fhir_deger(p) for p in params]}
    if _null_gerekce(params[0]):  # HAPI null sonucu: _valueX + data-absent-reason
        return {"t": "DEGER", "v": None, "okuma": "data-absent-reason"}
    if _degersiz(params[0]):
        if _tostring:
            return {"t": "DEGERSIZ", "v": None}
        r = sunucuda(taban, f"ToString({ifade})", _tostring=True)
        if r["t"] == "DEGER" and isinstance(r["v"], str):
            return {"t": "DEGER", "v": _metin_coz(r["v"]), "okuma": "ToString"}
        return {"t": "DEGERSIZ", "v": None, "tostring": r}
    return {"t": "DEGER", "v": _fhir_deger(params[0])}


def yerelde(ifadeler, motor):
    """cql_arac.mjs ile her ifadeyi tek tanımlı bir kütüphanede değerlendir."""
    with tempfile.TemporaryDirectory() as d:
        vakalar = []
        for i, x in enumerate(ifadeler):
            ad = f"S{i}"
            vakalar.append({"id": x["id"], "ad": ad,
                            "metin": f"library {ad} version '1.0.0'\ndefine \"E\": {x['ifade']}\n"})
        out = {}
        for v in vakalar:
            istek = {"dir": d, "kutuphane": v["ad"], "ifadeler": ["E"], "motor": motor,
                     "vakalar": [{"id": v["id"], "kaynaklar": {v["ad"]: v["metin"]}}]}
            p = subprocess.run(["node", str(ARAC), "degerlendir"], input=json.dumps(istek), capture_output=True,
                               text=True, encoding="utf-8", cwd=ARAC.parent)
            if "@@SONUC@@" not in p.stdout:
                out[v["id"]] = {"t": "MOTOR_HATASI", "v": p.stderr[-300:]}
                continue
            r = json.loads(p.stdout.split("@@SONUC@@", 1)[1])[0]
            j = {"t": "MOTOR_HATASI", "v": r["hata"]} if r["hata"] else r["degerler"].get("E")
            if isinstance(j, dict) and j.get("t") in ("HATA", "MOTOR_HATASI"):
                out[v["id"]] = {"t": "HATA", "v": str(j.get("v"))[:200]}
            else:
                out[v["id"]] = {"t": "DEGER", "v": _sade(j)}
        return out


def _sade(j):
    if j is None:
        return None
    t = j.get("t")
    if t in ("Boolean", "String"):
        return j["v"]
    if t == "Integer":
        return int(j["v"])
    if t == "Decimal":
        return float(j["v"])
    if t == "List":
        return [_sade(x) for x in j["v"]]
    return {k: v for k, v in j.items()}


def uyar(spec, sonuc):
    """Sonuç spesifikasyona uyuyor mu: True / False / None (belirsiz ya da karşılaştırılamaz)."""
    if spec == "belirsiz" or sonuc["t"] in ("ISLEM_YOK", "DEGERSIZ"):
        return None
    if spec == "HATA":
        return sonuc["t"] == "HATA"
    if sonuc["t"] != "DEGER":
        return False
    v = sonuc["v"]
    if isinstance(spec, bool) or isinstance(v, bool):
        return type(spec) is type(v) and spec == v
    if isinstance(spec, (int, float)) and isinstance(v, (int, float)):
        return abs(spec - v) < 1e-8
    if isinstance(spec, (int, float)) and isinstance(v, str):  # FHIR valueDecimal/valueInteger metin olabilir
        try:
            return abs(spec - float(v)) < 1e-8
        except ValueError:
            return False
    return spec == v


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--sunucu", action="append", default=[], help="AD=URL (FHIR taban adresi)")
    ap.add_argument("--yerel", action="store_true")
    ap.add_argument("--ifadeler", default=str(KOK / "ifadeler.json"))
    ap.add_argument("--cikti", default=str(KOK / "smoke_sonuc.json"))
    a = ap.parse_args()
    ifadeler = json.loads(Path(a.ifadeler).read_text(encoding="utf-8"))["ifadeler"]

    motorlar, bilgi = {}, {}
    for s in a.sunucu:
        ad, url = s.split("=", 1)
        url = url.rstrip("/")
        if not bekle(url):
            print(f"{ad}: {url}/metadata yanıt vermedi", file=sys.stderr)
            continue
        ops = islemler(url)
        bilgi[ad] = {"url": url, "islemler": ops}
        print(f"{ad}: ilan edilen işlemler: {', '.join(ops) or '-'}")
        motorlar[ad] = {x["id"]: sunucuda(url, x["ifade"]) for x in ifadeler}
        k0 = motorlar[ad].get("K0", {})
        if not (k0.get("t") == "DEGER" and uyar(2, k0)):
            # Kontrol ifadesi (1 + 1) çalışmıyorsa HATA sonuçları CQL hatası olarak yorumlanamaz.
            print(f"{ad}: kontrol ifadesi K0 başarısız ({k0}); bu sunucunun sonuçları yorumlanmadı", file=sys.stderr)
            bilgi[ad]["kontrol_basarisiz"] = True
            motorlar[ad] = {i: {**r, "t": "ISLEM_YOK"} for i, r in motorlar[ad].items()}
    if a.yerel:
        for m in ("cqf-js", "cql-execution"):
            motorlar[m] = yerelde(ifadeler, m)

    satirlar = []
    for x in ifadeler:
        satir = {"id": x["id"], "ifade": x["ifade"], "spec": x["spec"], "sonuc": {}}
        for m, r in motorlar.items():
            satir["sonuc"][m] = {**r[x["id"]], "uyar": uyar(x["spec"], r[x["id"]])}
        satirlar.append(satir)
    Path(a.cikti).write_text(json.dumps({"bilgi": bilgi, "satirlar": satirlar}, indent=1, ensure_ascii=False),
                             encoding="utf-8")

    adlar = list(motorlar)
    print("| No | İfade | Spec | " + " | ".join(adlar) + " |")
    print("|---|---|---|" + "---|" * len(adlar))
    for s in satirlar:
        hucre = []
        for m in adlar:
            r = s["sonuc"][m]
            deger = r["t"] if r["t"] in ("HATA", "ISLEM_YOK", "DEGERSIZ") else json.dumps(r["v"], ensure_ascii=False)
            if r.get("okuma"):
                deger += f" ({r['okuma']})"
            isaret = {True: "✓", False: "✗", None: "?"}[r["uyar"]]
            hucre.append(f"{deger} {isaret}")
        print(f"| {s['id']} | `{s['ifade']}` | {json.dumps(s['spec'], ensure_ascii=False)} | " + " | ".join(hucre) + " |")


if __name__ == "__main__":
    main()
