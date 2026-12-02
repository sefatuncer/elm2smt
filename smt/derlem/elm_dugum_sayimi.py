"""ELM derlem analizi: acik CQL kutuphanelerinde hangi ELM dugumleri ne siklikla geciyor,
ve onerilen SMT alt kumesi (T0/T1/T2) karar mantigi tanimlarinin ne kadarini kapsiyor?

Girdi: FHIR paket tarball'lari (.tgz) ve/veya Library-*.json dosyalari iceren klasorler.
Her Library kaynagindaki application/elm+json icerigi cozulur ve agac gezilir.

Kullanim:
    python -I elm_dugum_sayimi.py --corpus AD=yol1[,yol2] [--corpus AD2=yol3] [--json cikti.json]

Yalniz standart kutuphane kullanir. Tarball'lar diske acilmaz; uyeler bellekte okunur.
"""
import argparse
import base64
import collections
import glob
import json
import os
import sys
import tarfile

# Yardimci kutuphaneler (tip donusumu ve model bilgisi) analiz disi.
HARIC_KUTUPHANE = {"FHIRHelpers", "FHIR-ModelInfo", "FHIRCommon", "QICore-ModelInfo"}

# Tip belirtecleri ifade dugumu degildir; bu anahtarlarin altina inilmez.
ATLANAN_ANAHTAR = {
    "annotation", "resultTypeSpecifier", "signature", "operandTypeSpecifier",
    "asTypeSpecifier", "isTypeSpecifier", "elementType", "pointType",
    "typeSpecifier", "localId", "locator",
}

# Veri erisimi: bu dugumlerden birini iceren tanim "veri erisimi katmani" sayilir ve
# dogrulamada serbest degiskenle soyutlanir.
VERI = {
    "Retrieve", "Query", "AliasRef", "QueryLetRef", "With", "Without",
    "Sort", "ByExpression", "ByDirection", "ByColumn", "IdentifierRef",
}

# T0: onermeler mantigi, uc degerli null semantigi, tamsayi/ondalik aritmetik, kosullar.
T0 = {
    "Literal", "Null", "And", "Or", "Not", "Xor", "Implies",
    "IsNull", "IsTrue", "IsFalse", "Coalesce", "If", "Case", "CaseItem",
    "Equal", "Equivalent", "NotEqual", "Less", "LessOrEqual", "Greater", "GreaterOrEqual",
    "Add", "Subtract", "Multiply", "Divide", "TruncatedDivide", "Modulo", "Negate", "Abs",
    "Ceiling", "Floor", "Truncate", "Round", "Predecessor", "Successor",
    "MinValue", "MaxValue",
    "ExpressionRef", "ParameterRef", "OperandRef", "FunctionRef",
    "As", "ToInteger", "ToDecimal", "ToBoolean", "ToLong", "CanConvertQuantity",
}

# T1: miktar (ayni birim), tam hassasiyetli zaman, araliklar.
T1 = {
    "Quantity", "ToQuantity",
    "DateTime", "Date", "Time", "Today", "Now", "TimeOfDay",
    "DateFrom", "TimeFrom", "DateTimeComponentFrom", "ToDateTime", "ToDate", "ToTime",
    "DurationBetween", "DifferenceBetween", "CalculateAge", "CalculateAgeAt",
    "SameAs", "SameOrBefore", "SameOrAfter", "Before", "After",
    "Interval", "Start", "End", "In", "Contains", "IncludedIn", "Includes",
    "ProperIncludedIn", "ProperIncludes", "ProperIn", "ProperContains",
    "Overlaps", "OverlapsBefore", "OverlapsAfter", "Meets", "MeetsBefore", "MeetsAfter",
    "Starts", "Ends", "Width", "Size", "PointFrom",
}

# T2: terminoloji uyeligi (sabit kod kumeleri), soyutlanmis koleksiyon/kayit erisimi.
T2 = {
    "ValueSetRef", "CodeRef", "CodeSystemRef", "ConceptRef", "Code", "Concept",
    "InValueSet", "InCodeSystem", "AnyInValueSet", "AnyInCodeSystem", "ToConcept",
    "Exists", "Count", "First", "Last", "SingletonFrom",
    "Property", "Tuple", "Instance", "Is", "List", "ToList",
}


# T3 (sinirli liste kodlamasi): tek kaynakli, let/iliski/siralama/aggregate icermeyen sorgular.
# Liste en fazla k elemanli sembolik kayitla kodlanir (small-scope varsayimi).
T3_EK = {"Retrieve", "Query", "AliasRef", "IdentifierRef"}

# v0.2 dize soyutlamasi: dizeler yorumlanmamis terimdir; asagidaki islemler yorumlanmamis fonksiyon
# olarak kodlanir (esitlik korunur, icerik modellenmez). Kanit saglam kalir, karsi ornek sahte olabilir.
# Sonucu liste olan (Split, SplitOnMatches) ve listeyle ortak adli (Length, Indexer) islemler dahil degil.
DIZE = {
    "Concatenate", "Combine", "ToString", "Upper", "Lower", "Substring", "ReplaceMatches",
    "StartsWith", "EndsWith", "Matches", "PositionOf", "LastPositionOf",
}


def _liste(x):
    if x is None:
        return []
    return x if isinstance(x, list) else [x]


def sorgular_basit_mi(dugum):
    """Agactaki her Query dugumu tek kaynakli ve let/relationship/sort/aggregate'siz mi?"""
    if isinstance(dugum, dict):
        if dugum.get("type") == "Query":
            if len(_liste(dugum.get("source"))) != 1:
                return False
            for k in ("let", "relationship", "sort", "aggregate"):
                if _liste(dugum.get(k)):
                    return False
        return all(sorgular_basit_mi(v) for k, v in dugum.items() if k not in ATLANAN_ANAHTAR)
    if isinstance(dugum, list):
        return all(sorgular_basit_mi(x) for x in dugum)
    return True


XSI_TYPE = "{http://www.w3.org/2001/XMLSchema-instance}type"


def _xml_to_dict(e):
    tag = e.tag.split("}")[-1]
    d = {}
    t = e.attrib.get(XSI_TYPE)
    if t:
        d["type"] = t.split(":")[-1]
    for k, v in e.attrib.items():
        if k != XSI_TYPE:
            d[k.split("}")[-1]] = v
    for c in e:
        ct = c.tag.split("}")[-1]
        if ct in ATLANAN_ANAHTAR:
            continue
        d.setdefault(ct, []).append(_xml_to_dict(c)[1])
    return tag, d


def elm_xml_coz(ham):
    import xml.etree.ElementTree as ET
    kok = ET.fromstring(ham)
    _, lib = _xml_to_dict(kok)
    ident = (_liste(lib.get("identifier")) or [{}])[0].get("id")
    defs = []
    for st in _liste(lib.get("statements")):
        defs.extend(_liste(st.get("def")))
    for d in defs:
        if "expression" in d:
            d["expression"] = _liste(d["expression"])
    return {"library": {"identifier": {"id": ident}, "statements": {"def": defs}}}


def katman(dugum_turu, dize=False):
    if dugum_turu in VERI:
        return "VERI"
    if dugum_turu in T0:
        return "T0"
    if dugum_turu in T1:
        return "T1"
    if dugum_turu in T2:
        return "T2"
    if dize and dugum_turu in DIZE:
        return "TD"
    return "DISI"


def sinifla(ifade, turler, dize=False):
    """Tanim sinifi: T0, T1, T2, TD (yalniz dize soyutlamasiyla), VERI-T3, VERI ya da DISI."""
    katmanlar = {katman(t, dize) for t in turler}
    if "VERI" in katmanlar:
        izinli = T0 | T1 | T2 | T3_EK | (DIZE if dize else set())
        basit = set(turler) <= izinli and sorgular_basit_mi(ifade)
        return "VERI-T3" if basit else "VERI"
    for sinif, kume in (("T0", {"T0"}), ("T1", {"T0", "T1"}), ("T2", {"T0", "T1", "T2"}),
                        ("TD", {"T0", "T1", "T2", "TD"})):
        if katmanlar <= kume:
            return sinif
    return "DISI"


def gez(dugum, cikti):
    if isinstance(dugum, dict):
        t = dugum.get("type")
        if isinstance(t, str) and not t.endswith("TypeSpecifier") and t not in ("ExpressionDef", "FunctionDef"):
            cikti.append(t)
        for k, v in dugum.items():
            if k in ATLANAN_ANAHTAR:
                continue
            gez(v, cikti)
    elif isinstance(dugum, list):
        for x in dugum:
            gez(x, cikti)


def library_kaynaklari(yol):
    """yol: .tgz dosyasi ya da Library JSON'lari iceren klasor. (ad, elm_dict) uretir."""
    def coz(ham, kaynak_adi):
        try:
            r = json.loads(ham)
        except Exception:
            return None
        if not isinstance(r, dict) or r.get("resourceType") != "Library":
            return None
        icerik = {c.get("contentType"): c.get("data") for c in r.get("content", []) or [] if c.get("data")}
        ad = r.get("name") or r.get("id") or kaynak_adi
        try:
            if "application/elm+json" in icerik:
                return ad, json.loads(base64.b64decode(icerik["application/elm+json"]))
            if "application/elm+xml" in icerik:
                return ad, elm_xml_coz(base64.b64decode(icerik["application/elm+xml"]))
        except Exception as hata:
            print(f"[uyari] {ad}: ELM cozulemedi ({hata})", file=sys.stderr)
        return None

    if os.path.isfile(yol) and yol.endswith((".tgz", ".tar.gz")):
        with tarfile.open(yol, "r:gz") as t:
            for m in t.getmembers():
                ad = os.path.basename(m.name)
                if m.isfile() and ad.startswith("Library-") and ad.endswith(".json"):
                    f = t.extractfile(m)
                    if f:
                        sonuc = coz(f.read(), ad)
                        if sonuc:
                            yield sonuc
    elif os.path.isdir(yol):
        for p in sorted(glob.glob(os.path.join(yol, "*.json"))):
            with open(p, "rb") as f:
                sonuc = coz(f.read(), os.path.basename(p))
            if sonuc:
                yield sonuc


def analiz_et(yollar):
    kutuphaneler = {}
    for yol in yollar:
        for ad, elm in library_kaynaklari(yol):
            ident = (elm.get("library", {}).get("identifier", {}) or {}).get("id") or ad
            if ident in HARIC_KUTUPHANE or ad in HARIC_KUTUPHANE:
                continue
            kutuphaneler[ident] = elm  # ayni kutuphane iki kez gelirse sonuncusu

    toplam_dugum = collections.Counter()
    mantik_dugum = collections.Counter()
    tanimlar = {"ifade": [], "fonksiyon": []}
    for ident, elm in kutuphaneler.items():
        defs = (elm.get("library", {}).get("statements", {}) or {}).get("def", []) or []
        for d in defs:
            if d.get("name") == "Patient" and d.get("context") == "Patient":
                continue
            turler = []
            gez(d.get("expression"), turler)
            if not turler:
                continue
            toplam_dugum.update(turler)
            sinif = sinifla(d.get("expression"), turler)
            sinif_v02 = sinifla(d.get("expression"), turler, dize=True)
            if not sinif.startswith("VERI"):
                mantik_dugum.update(turler)
            tur = "fonksiyon" if d.get("type") == "FunctionDef" else "ifade"
            disi = sorted({t for t in turler if katman(t) == "DISI"})
            disi_v02 = sorted({t for t in turler if katman(t, dize=True) == "DISI"})
            tanimlar[tur].append({"kutuphane": ident, "ad": d.get("name"), "sinif": sinif, "disi": disi,
                                  "sinif_v02": sinif_v02, "disi_v02": disi_v02})
    return kutuphaneler, toplam_dugum, mantik_dugum, tanimlar


def ozet(ad, kutuphaneler, toplam_dugum, mantik_dugum, tanimlar):
    sat = []
    ifade = tanimlar["ifade"]
    sayac = collections.Counter(x["sinif"] for x in ifade)
    veri = sayac["VERI"] + sayac["VERI-T3"]
    mantik = len(ifade) - veri
    kum = lambda *s: sum(sayac[k] for k in s)
    yuzde = lambda a, b: (100.0 * a / b) if b else 0.0
    sat.append(f"## {ad}")
    sat.append(f"- Kutuphane: {len(kutuphaneler)}; ifade tanimi: {len(ifade)}; fonksiyon tanimi: {len(tanimlar['fonksiyon'])}")
    sat.append(f"- Veri erisimi tanimi (sorgu iceren): {veri} ({yuzde(veri, len(ifade)):.1f}%)")
    sat.append(f"  - bunlardan T3'e uygun basit sorgu: {sayac['VERI-T3']} ({yuzde(sayac['VERI-T3'], veri):.1f}%)")
    sat.append(f"- Tum ifade tanimlarinda kapsam (T0-T2 mantik + T3 sorgu): "
               f"{kum('T0','T1','T2','VERI-T3')} / {len(ifade)} ({yuzde(kum('T0','T1','T2','VERI-T3'), len(ifade)):.1f}%)")
    sat.append(f"- Karar mantigi tanimi: {mantik}")
    sat.append(f"  - T0 icinde: {kum('T0')} ({yuzde(kum('T0'), mantik):.1f}%)")
    sat.append(f"  - T0+T1 icinde: {kum('T0','T1')} ({yuzde(kum('T0','T1'), mantik):.1f}%)")
    sat.append(f"  - T0+T1+T2 icinde: {kum('T0','T1','T2')} ({yuzde(kum('T0','T1','T2'), mantik):.1f}%)")
    sat.append(f"  - Alt kume disi: {sayac['DISI']} ({yuzde(sayac['DISI'], mantik):.1f}%)")
    fs = collections.Counter(x["sinif"] for x in tanimlar["fonksiyon"])
    fv = fs["VERI"] + fs["VERI-T3"]
    fm = len(tanimlar["fonksiyon"]) - fv
    sat.append(f"- Fonksiyon tanimlari: veri {fv} (T3 {fs['VERI-T3']}), mantik {fm}, mantikta alt kume ici {fm - fs['DISI']}")
    vdisi = collections.Counter(t for x in ifade if x["sinif"] == "VERI" for t in set(x["disi"]))
    sat.append("- T3 disinda kalan sorgulardaki alt kume disi dugumler (tanim sayisi): " +
               ", ".join(f"{t} {c}" for t, c in vdisi.most_common(10)))
    disi_sayac = collections.Counter(t for x in ifade if x["sinif"] == "DISI" for t in x["disi"])
    sat.append("- Karar mantigi tanimlarini alt kume disina iten dugumler (tanim sayisi): " +
               ", ".join(f"{t} {c}" for t, c in disi_sayac.most_common(12)))
    s2 = collections.Counter(x["sinif_v02"] for x in ifade)
    k2 = lambda *s: sum(s2[k] for k in s)
    sat.append(f"- v0.2 (dize soyutlamasi): tum ifade tanimlarinda kapsam "
               f"{k2('T0','T1','T2','TD','VERI-T3')} / {len(ifade)} ({yuzde(k2('T0','T1','T2','TD','VERI-T3'), len(ifade)):.1f}%); "
               f"karar mantiginda {k2('T0','T1','T2','TD')} / {mantik} ({yuzde(k2('T0','T1','T2','TD'), mantik):.1f}%), "
               f"yalniz dize soyutlamasiyla giren {s2['TD']}; T3'e uygun sorgu {s2['VERI-T3']} ({yuzde(s2['VERI-T3'], veri):.1f}%)")
    d2 = collections.Counter(t for x in ifade if x["sinif_v02"] == "DISI" for t in x["disi_v02"])
    sat.append("- v0.2'de karar mantigini alt kume disinda birakan dugumler (tanim sayisi): " +
               (", ".join(f"{t} {c}" for t, c in d2.most_common(12)) or "-"))
    sat.append("- Karar mantigi tanimlarinda en sik 25 dugum (katman): " +
               ", ".join(f"{t} {c} [{katman(t)}]" for t, c in mantik_dugum.most_common(25)))
    return "\n".join(sat)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", action="append", required=True, help="AD=yol1[,yol2]")
    ap.add_argument("--json", help="ayrintili sonuc dosyasi")
    a = ap.parse_args()
    tum = {}
    for c in a.corpus:
        ad, yollar = c.split("=", 1)
        k, td, md, tn = analiz_et(yollar.split(","))
        print(ozet(ad, k, td, md, tn))
        print()
        tum[ad] = {"kutuphane_sayisi": len(k), "tanimlar": tn,
                   "toplam_dugum": dict(td), "mantik_dugum": dict(md)}
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(tum, f, ensure_ascii=False, indent=1)


if __name__ == "__main__":
    main()
