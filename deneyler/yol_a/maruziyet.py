"""Motor ayrışmalarının ve belirsizliklerin gerçek kütüphanelerdeki yapısal maruziyeti.

Her ayrışma (D) ve belirsizlik (B) için onu tetikleyebilecek ELM yapısı tanımlanır. Derlemlerdeki (CDC Opioid,
WHO SMART Immunizations, WHO SMART HIV) yapılar sayılır: düğüm sayısı, onları içeren tanım (ExpressionDef ve
FunctionDef) sayısı ve örnekler. Yapının varlığı tetiklenmenin ön koşuludur, yeterli koşulu değildir. Tetikleyici veri
koşulu (ör. ay sonu doğum, iki ucu birden null) ayrıca değerlendirilir.

Google CQL'e özgü ayrışmalar (G serisi) de aynı biçimde sayılır. Google motoru bu kütüphanelerin çoğunu
ayrıştıramadığı için bu sayılar "motor bu kütüphaneleri çalıştırabilseydi" maruziyetidir.
Blaze'e özgü ayrışmalar (L serisi) da sayılır: L4 ve L8 (fark), L5 (listede null üyeliği; olumsuzlanan
üyelik ayrıca, çünkü null ile false yalnız `not` altında ayrışır), L6 ve L9 (yalnız derleme zamanı sabit yolu), L11
(uzunluğu veriden gelen Substring; literal argümanlı ama derlemede katlanmayan uzunluk sayılmaz). Blaze'deki D9 (çalışma
zamanında null olan ayırıcı) D9 satırıyla aynı yapıdır.

Ek denetim (D5): derlemlerdeki ELM düğüm türlerinden cql-execution'ın tanımadıkları (builder.js bunları sessizce null
yapar). Sorgu, sıralama ve ilişki bileşenleri builder dışından kurulduğu için ayrıca listelenir ve elle denetlenir.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/maruziyet.py --pkg <dizin> --dugum <cqljs_dugum_*.json>...
"""
from __future__ import annotations

import argparse
import json
import shutil
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "derlem"))
from anlamsal_kapsam import derlem_derle  # noqa: E402
from elm_dugum_sayimi import ATLANAN_ANAHTAR, HARIC_KUTUPHANE  # noqa: E402

DEGISKEN = {"ExpressionRef", "ParameterRef", "OperandRef", "Property", "AliasRef", "QueryLetRef", "FunctionRef",
            "Retrieve", "IdentifierRef", "Now", "Today", "TimeOfDay", "Query", "First", "Last", "SingletonFrom"}
TOPLAM = {"Count", "Sum", "Avg", "Median", "Mode", "Variance", "StdDev", "PopulationVariance",
          "PopulationStdDev", "AllTrue", "AnyTrue", "Product", "GeometricMean"}


def tip(n):
    return ((n or {}).get("resultTypeName") or "").split("}")[-1]


def dugumler(x, ata=()):
    """(düğüm, ata türleri) üretir; tip belirteçlerine inmez."""
    if isinstance(x, dict):
        if "type" in x:
            yield x, ata
            ata = ata + (x["type"],)
        for k, v in x.items():
            if k not in ATLANAN_ANAHTAR:
                yield from dugumler(v, ata)
    elif isinstance(x, list):
        for v in x:
            yield from dugumler(v, ata)


def degisken_mi(n):
    return any(d.get("type") in DEGISKEN for d, _ in dugumler(n))


def referanslar(n):
    out = set()
    for d, _ in dugumler(n):
        t = d.get("type")
        if t in ("ExpressionRef", "ParameterRef", "OperandRef", "AliasRef", "QueryLetRef", "IdentifierRef"):
            out.add((t, d.get("libraryName"), d.get("name")))
        elif t == "Property":
            out.add((t, d.get("scope"), d.get("path")))
        elif t in ("Now", "Today"):
            out.add((t,))
    return out


def null_mu(n):
    return n is not None and (n.get("type") == "Null" or (n.get("type") == "As" and null_mu(n.get("operand"))))


NULL_OLAMAZ = {"Now", "Today", "ParameterRef"}  # değerlendirme zamanı ve parametreler (WHO'da Today parametresi)


def liste_mi(x):
    x = x or {}
    return x.get("type") == "List" or (x.get("resultTypeSpecifier") or {}).get("type") == "ListTypeSpecifier"


def null_eleman_olabilir(x):
    """Liste ifadesi null eleman içerebilir mi: liste seçicisi ya da return'lü sorgu (Retrieve sonucu içermez)."""
    x = x or {}
    return x.get("type") == "List" or (x.get("type") == "Query" and bool(x.get("return")))


def yapilar(n, ata, asiri_yuklu, takma, tanimlar=None):
    """Düğümün dokunduğu yapı sınıfları. tanimlar: (kütüphane, ad) -> ifade (G13'te başvuruyu çözmek için)."""
    t = n.get("type")
    out = []
    if t == "Interval":
        lo, hi = n.get("low"), n.get("high")
        if null_mu(lo) or null_mu(hi):
            out.append("D3/D4: null uçlu aralık seçicisi (açık ya da kapalı null sınır)")
        elif degisken_mi(lo) and degisken_mi(hi):
            out.append("D2: iki ucu da veriden gelen aralık (ters sıra hata vermeli)")
            ortak = referanslar(lo) & referanslar(hi)
            if {r for r in ortak if r[0] not in NULL_OLAMAZ}:
                out.append("D1: iki ucu aynı veri değerinden türeyen aralık (değer null ise iki uç birden null)")
            elif ortak:
                out.append("D1-dışı: iki ucu aynı zaman/parametre değerinden türeyen aralık (null olamaz)")
    if t == "FunctionRef" and n.get("libraryName") == "FHIRHelpers" and n.get("name") == "ToInterval":
        out.append("D1/D2: FHIRHelpers.ToInterval (Period/Range; iki uç da veriden)")
    if t == "Length" and (n.get("operand") or {}).get("type") != "As" and degisken_mi(n.get("operand")):
        out.append("D6/B3: As olmayan, değişken işlenenli Length")
    if t == "LastPositionOf":
        out.append("D7: LastPositionOf")
    if t == "Combine":
        out.append("D8: Combine (null eleman)")
        if n.get("separator") is not None and degisken_mi(n.get("separator")):
            out.append("D9: Combine, değişken ayırıcı")
    if t in ("DurationBetween", "CalculateAgeAt", "CalculateAge") and n.get("precision") in ("Year", "Month"):
        islenen = n.get("operand")
        islenen = islenen[0] if isinstance(islenen, list) else islenen
        out.append(f"D10: yıl/ay süresi ya da yaşı ({t}, {tip(islenen) or '?'})")
        if t != "DurationBetween" and tip(islenen) == "DateTime":
            out.append("B7: DateTime doğumdan yıl/ay yaşı")
    if t == "DifferenceBetween" and n.get("precision") == "Week":
        out.append("D11: hafta farkı")
    if t in ("DurationBetween", "DifferenceBetween") and n.get("precision") in ("Day", "Week", "Month", "Year"):
        islenen = n.get("operand") or [{}]
        if any(tip(o) == "DateTime" for o in islenen):
            out.append("B8: DateTime gün ve üstü süre/fark (ofset, yaz saati)")
    if t in ("Add", "Subtract") and tip(n) in ("Date", "DateTime"):
        out.append("D12/B10: Date/DateTime aritmetiği (yalnız aralık ucunda tetiklenir)")
    if t in ("Date", "DateTime") and any(degisken_mi(n.get(k)) for k in ("year", "month", "day")):
        out.append("D13/B9: değişken bileşenli Date/DateTime seçicisi")
    hedef_lib = takma.get(n.get("libraryName"), n.get("libraryName"))
    if t == "FunctionRef" and (hedef_lib, n.get("name"), len(n.get("operand") or [])) in asiri_yuklu:
        hedef = "FHIRHelpers" if hedef_lib == "FHIRHelpers" else f"{hedef_lib}.{n.get('name')}"
        out.append(f"D14: aşırı yüklenmiş fonksiyon çağrısı ({hedef})")
    if t == "Message":
        out.append("D15/B11: Message")
    if t == "Query" and not n.get("return"):
        kaynaklar = n.get("source") or []
        if any((s.get("expression") or {}).get("type") != "Retrieve" for s in kaynaklar) and set(ata) & TOPLAM:
            out.append("B1: return'süz, Retrieve dışı kaynaklı sorgu bir toplamanın içinde")
    if t in ("ProperIn", "ProperContains", "ProperIncludedIn", "ProperIncludes"):
        out.append("B2: Proper* işlemleri")
    if t == "Substring":
        out.append("B4: Substring")
    # Google CQL (G serisi)
    if t == "Exists":
        op = n.get("operand") or {}
        if null_eleman_olabilir(op):
            out.append("G13: exists, işleneni liste seçicisi ya da return'lü sorgu (null eleman olabilir)")
        elif op.get("type") == "ExpressionRef" and tanimlar is not None:
            hedef = (takma.get(op.get("libraryName"), op.get("libraryName")), op.get("name"))
            if null_eleman_olabilir(tanimlar.get(hedef)):
                out.append("G13 (dolaylı): exists, işleneni liste seçicisi ya da return'lü sorgu tanımına başvuru")
    if t in ("PositionOf", "LastPositionOf"):
        out.append("G11: PositionOf/LastPositionOf (bayt konumu)")
    if t == "Length" and dize_mi(n.get("operand")):
        out.append("G11: dize Length (bayt sayısı)")
    if t == "Indexer" and dize_mi((n.get("operand") or [None])[0]):
        out.append("G11: dize indeksleyici")
    if t == "DifferenceBetween" and n.get("precision") in ("Hour", "Minute", "Second", "Millisecond"):
        out.append("G1: saat ve altı hassasiyette fark")
    if t == "Interval" and (n.get("lowClosed") is False or n.get("highClosed") is False):
        lo, hi = n.get("low"), n.get("high")
        if tip(lo) in ("Date", "DateTime") or tip(hi) in ("Date", "DateTime"):
            out.append("G3: açık sınırlı Date/DateTime aralık seçicisi")
    if t in ("Add", "Subtract") and tip(n) in ("Date", "DateTime"):
        q = (n.get("operand") or [None, None])[1] or {}
        if q.get("type") == "Quantity":
            if str(q.get("unit", "")).lower() in ("month", "months", "mo", "year", "years", "a"):
                out.append("G6: Date/DateTime'a sabit ay/yıl ekleme ya da çıkarma")
        else:
            out.append("G6?: Date/DateTime aritmetiği, süre sabit değil (birim bilinmiyor)")
    if t in ("Add", "Subtract", "Multiply", "Divide") and tip(n) in ("Decimal", "Quantity"):
        out.append("G7: Decimal/Quantity aritmetiği (float64)")
    # Blaze (L serisi)
    if t == "DifferenceBetween":
        tipler = {tip(o) for o in (n.get("operand") or [])}
        if "DateTime" in tipler:
            out.append(f"L8: DateTime farkı (Blaze: süre + işaret; {n.get('precision')})")
        elif "Date" in tipler:
            out.append(f"L4: Date farkı (Blaze: süre; {n.get('precision')})")
        else:
            out.append("L4/L8: fark, işlenen tipi bilinmiyor")
    if t in ("In", "Contains"):
        ops = n.get("operand") or [{}, {}]
        liste, eleman = (ops[1], ops[0]) if t == "In" else (ops[0], ops[1])
        if liste_mi(liste) and degisken_mi(eleman):
            out.append("L5: listede değişken eleman üyeliği (eleman null olabilir)")
            if "Not" in ata:
                out.append("L5 (olumsuzlanmış): not (X in liste); null ile false burada ayrışır")
    if t == "Case" and null_mu(n.get("comparand")):
        out.append("L6: seçicisi sabit null olan case")
    if t == "Interval" and not degisken_mi(n.get("low")) and not degisken_mi(n.get("high")) and \
            ((null_mu(n.get("low")) and n.get("lowClosed") is False) or (null_mu(n.get("high")) and n.get("highClosed") is False)):
        out.append("L9: sabit uçlu aralıkta açık null sınır")
    if t == "Substring" and n.get("length") is not None and degisken_mi(n.get("length")):
        out.append("L11: uzunluğu veriden gelen Substring (Blaze: iç hata)")
    return out


def dize_mi(o):
    """İşlenen String tipinde mi (çevirmen tipi ya da As)."""
    o = o or {}
    return tip(o) == "String" or str(o.get("asType", "")).endswith("String")


def tara(elm):
    """Derlem ELM'lerinde yapıları sayar."""
    tanimlar_fn = defaultdict(list)
    for lib, e in elm.items():
        for d in (e.get("library", {}).get("statements", {}) or {}).get("def", []) or []:
            if d.get("type") == "FunctionDef":
                tanimlar_fn[(lib, d["name"], len(d.get("operand") or []))].append(d)
    asiri_yuklu = {k for k, v in tanimlar_fn.items() if len(v) > 1}
    tanimlar = {(lib, d.get("name")): d.get("expression") for lib, e in elm.items()
                for d in (e.get("library", {}).get("statements", {}) or {}).get("def", []) or []
                if d.get("type") != "FunctionDef"}
    sayim = defaultdict(lambda: {"dugum": 0, "tanim": set(), "ornek": []})
    turler = Counter()
    for lib, e in sorted(elm.items()):
        if lib in HARIC_KUTUPHANE:
            continue
        takma = {i.get("localIdentifier"): i.get("path") for i in
                 (e.get("library", {}).get("includes", {}) or {}).get("def", []) or []}
        takma[None] = lib
        for d in (e.get("library", {}).get("statements", {}) or {}).get("def", []) or []:
            if d.get("name") == "Patient" and d.get("context") == "Patient":
                continue
            for n, ata in dugumler(d.get("expression")):
                turler[n["type"]] += 1
                for y in yapilar(n, ata, asiri_yuklu, takma, tanimlar):
                    s = sayim[y]
                    s["dugum"] += 1
                    s["tanim"].add(f"{lib}.{d['name']}")
                    if len(s["ornek"]) < 4 and f"{lib}.{d['name']}" not in s["ornek"]:
                        s["ornek"].append(f"{lib}.{d['name']}")
    asiri = sorted(f"{a}.{b}/{c} ({len(tanimlar_fn[(a, b, c)])} tanım)" for a, b, c in asiri_yuklu
                   if a not in HARIC_KUTUPHANE)
    return {k: {"dugum": v["dugum"], "tanim": len(v["tanim"]), "ornek": v["ornek"]} for k, v in sorted(sayim.items())}, \
        turler, asiri


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", required=True, help="CDC, WHO Imm ve WHO HIV .tgz paketlerinin dizini")
    ap.add_argument("--dugum", nargs="+", required=True, help="cql-execution sürümlerinin ifade sınıfı listeleri")
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "maruziyet.json"))
    a = ap.parse_args()
    pkg = Path(a.pkg)
    cdc = str(pkg / "fhir.cdc.opioid-cds-r4.tgz")
    derlemler = {"CDC": [cdc], "WHO-Imm": [str(pkg / "smart.who.int.immunizations.tgz")],
                 "WHO-HIV": [str(pkg / "smart.who.int.hiv.tgz")]}
    taninan = {Path(f).stem.replace("cqljs_dugum_", ""): set(json.loads(Path(f).read_text())) for f in a.dugum}
    sonuc = {}
    for ad, yollar in derlemler.items():
        dizin = Path(tempfile.mkdtemp(prefix="maruz_"))
        try:
            elm, derlenemeyen = derlem_derle(yollar, dizin, bagimliliklar=[cdc])
        finally:
            shutil.rmtree(dizin, ignore_errors=True)
        yapi, turler, asiri = tara(elm)
        tum_turler = Counter()
        for lib, e in elm.items():  # yardımcı kütüphaneler dahil: motor onları da çalıştırır
            for d in (e.get("library", {}).get("statements", {}) or {}).get("def", []) or []:
                for n, _ in dugumler(d.get("expression")):
                    tum_turler[n["type"]] += 1
        tanimsiz = {s: {t: c for t, c in sorted(tum_turler.items()) if t not in tn} for s, tn in taninan.items()}
        n_tanim = sum(len([d for d in (e.get("library", {}).get("statements", {}) or {}).get("def", []) or []
                           if not (d.get("name") == "Patient" and d.get("context") == "Patient")])
                      for lib, e in elm.items() if lib not in HARIC_KUTUPHANE)
        sonuc[ad] = {"kutuphane": len([x for x in elm if x not in HARIC_KUTUPHANE]), "tanim": n_tanim,
                     "derlenemeyen": derlenemeyen, "yapilar": yapi, "asiri_yuklu_fonksiyonlar": asiri,
                     "cqljs_tanimadigi_dugumler": tanimsiz}
        print(f"\n## {ad}: kütüphane {sonuc[ad]['kutuphane']}, tanım {n_tanim}, derlenemeyen {derlenemeyen}")
        for k, v in yapi.items():
            print(f"  {k}: düğüm {v['dugum']}, tanım {v['tanim']}  örn. {', '.join(v['ornek'][:2])}")
        print(f"  aşırı yüklü (yardımcılar hariç): {asiri[:12]}{' …' if len(asiri) > 12 else ''} ({len(asiri)})")
        for s, x in tanimsiz.items():
            print(f"  cql-execution {s} tanımıyor: {x}")
    Path(a.json).write_text(json.dumps(sonuc, indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
