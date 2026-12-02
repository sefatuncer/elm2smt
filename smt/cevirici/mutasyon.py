"""Mutasyon analizi: doğrulamanın (K1, K2) güçlü bir test baz çizgisine ek katkısı.

Mutantlar karar kütüphanesinin ELM'si üzerinde üretilir (CQL metni üzerinde değil): her mutant tek bir düğüm
değişikliğidir. İşleçler:
  ROR  ilişkisel işleç değişimi (< <= > >= = !=; sınır kayması ve tersine çevirme)
  LCR  and <-> or
  CSH  Integer literal ve süre (Quantity) değeri +-1 (eşik ve çıktı kayması)
  SRV  dize çıktısının başka bir çıktı değeriyle değişimi
  NCR  null denetimi kaldırma (is null -> false; is true X -> X)
  NOT  not kaldırma
  ICF  aralık kapalılığının çevrilmesi (alt / üst)
  BSW  if dallarının yer değiştirmesi
  CSO  case satırlarının sırasının değişimi (komşu satırlar)

Her mutant için:
  1. Eşdeğerlik (Z3): mutant bütün çıktılarda özgün mantıkla aynı mı? Aynıysa eşdeğer mutanttır ve paydadan
     çıkarılır. Test temelli mutasyon analizinin bilinen sorunu olan eşdeğer mutantlar burada kanıtla ayrılır.
  2. Test baz çizgileri (güçten zayıfa). Beklenen çıktılar özgün mantıktan alınır, yani test kahini kusursuz
     varsayılır; bu, test lehine bir varsayımdır.
       test_guclu     sınır değerleri (her sabit için c-1, c, c+1), null, eşit zaman damgası ve pencere ucu +-1 ms;
                      ikili kapsama (pairwise)
       test_nullsuz   aynı, null değerler olmadan
       test_her_deger aynı değer kümesi, her değer en az bir kez (each-choice); en ucuz sistematik küme
       test_rastgele  test_guclu ile aynı sayıda rastgele vektör (null olasılığı 0,2); sınır bilgisi yok
  3. K1: özellik kataloğu (MutOzellik: genel güvenlik G*, yönerge eşiği E*) ve ilişkisel monotonluk.
  4. K2: bağımsız karar tablosu (MutTablo) ile eşdeğerlik.

Testler, çeviri doğrulamasında motorlarla uyumu ölçülmüş sembolik modelin somut değerlendirmesiyle koşulur.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/mutasyon.py
"""

from __future__ import annotations

import argparse
import collections
import copy
import itertools
import json
import random
import subprocess
import sys
import time
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceviri_dogrulama import ARAC, CQL, ELM, TABAN  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402
from kanit import KLINIK_ZAMAN, fark, kanitla  # noqa: E402

KOK = Path(__file__).resolve().parent
KARAR, OZELLIK, TABLO = "MutKarar", "MutOzellik", "MutTablo"
CIKTILAR = ["Zamaninda", "Sinif", "Eylem", "Uygun"]
GIRDI = {"X": "Integer", "Y": "Integer", "B1": "Boolean", "B2": "Boolean", "T1": "DateTime", "T2": "DateTime"}
H = 3_600_000
F = z3.BoolVal(False)

ROR = {"Less": ["LessOrEqual", "GreaterOrEqual"], "LessOrEqual": ["Less", "Greater"],
       "Greater": ["GreaterOrEqual", "LessOrEqual"], "GreaterOrEqual": ["Greater", "Less"],
       "Equal": ["NotEqual"], "NotEqual": ["Equal"]}


# ---- mutant üretimi ----
def _bool_literal(deger: bool, ornek: dict) -> dict:
    return {"type": "Literal", "locator": ornek.get("locator"), "resultTypeName": "{urn:hl7-org:elm-types:r1}Boolean",
            "valueType": "{urn:hl7-org:elm-types:r1}Boolean", "value": "true" if deger else "false"}


def _adaylar(n: dict, cikti_dizeleri: list[str]):
    """Bir düğüm için (işleç, açıklama, yeni_düğüm) adayları."""
    t = n.get("type")
    for alt in ROR.get(t, []):
        yield "ROR", f"{t} -> {alt}", {**n, "type": alt}
    if t in ("And", "Or"):
        alt = "Or" if t == "And" else "And"
        yield "LCR", f"{t} -> {alt}", {**n, "type": alt}
    if t == "Literal" and n["valueType"].endswith("Integer"):
        for d in (-1, 1):
            yield "CSH", f"{n['value']} -> {int(n['value']) + d}", {**n, "value": str(int(n["value"]) + d)}
    if t == "Quantity":
        for d in (-1, 1):
            yield "CSH", f"{n['value']} {n.get('unit')} -> {n['value'] + d}", {**n, "value": n["value"] + d}
    if t == "Literal" and n["valueType"].endswith("String") and n["value"] in cikti_dizeleri:
        for s in cikti_dizeleri:
            if s != n["value"]:
                yield "SRV", f"'{n['value']}' -> '{s}'", {**n, "value": s}
    if t == "IsNull":
        yield "NCR", "is null -> false", _bool_literal(False, n)
    if t == "IsTrue":
        yield "NCR", "is true X -> X", n["operand"]
    if t == "Not":
        yield "NOT", "not X -> X", n["operand"]
    if t == "Interval":
        yield "ICF", "alt sınır kapalılığı", {**n, "lowClosed": not n.get("lowClosed", True)}
        yield "ICF", "üst sınır kapalılığı", {**n, "highClosed": not n.get("highClosed", True)}
    if t == "If":
        yield "BSW", "then <-> else", {**n, "then": n["else"], "else": n["then"]}
    if t == "Case":
        for i in range(len(n["caseItem"]) - 1):
            items = list(n["caseItem"])
            items[i], items[i + 1] = items[i + 1], items[i]
            yield "CSO", f"satır {i + 1} <-> {i + 2}", {**n, "caseItem": items}


def _gez(n, yol):
    if isinstance(n, dict):
        if "type" in n:
            yield yol, n
        for k, v in n.items():
            if k in ("annotation", "signature", "resultTypeSpecifier"):
                continue
            yield from _gez(v, yol + [k])
    elif isinstance(n, list):
        for i, x in enumerate(n):
            yield from _gez(x, yol + [i])


def mutantlar(lib: dict):
    dizeler = sorted({n["value"] for _, n in _gez(lib["statements"], []) if n.get("type") == "Literal"
                      and n["valueType"].endswith("String")})
    out = []
    for i, s in enumerate(lib["statements"]["def"]):
        if s.get("type") == "FunctionDef":
            continue
        for yol, n in _gez(s["expression"], ["statements", "def", i, "expression"]):
            for islec, aciklama, yeni in _adaylar(n, dizeler):
                m = copy.deepcopy(lib)
                hedef = m
                for k in yol[:-1]:
                    hedef = hedef[k]
                hedef[yol[-1]] = copy.deepcopy(yeni)
                out.append({"id": f"M{len(out) + 1:03d}", "islec": islec, "tanim": s["name"],
                            "konum": n.get("locator"), "aciklama": aciklama, "lib": m})
    return out


# ---- çeviri yardımcıları ----
def cevirici(kok, kutuphane_degisimi=None, ek=""):
    cv = Cevirici(ELM, kok, ek=ek, ortak=() if not ek else tuple(f"Girdi.{a}" for a in GIRDI if a != "X"),
                  zaman_araligi=KLINIK_ZAMAN)
    if kutuphane_degisimi is not None:
        cv._elm[KARAR] = kutuphane_degisimi
    return cv


def cikti_terimleri(cv):
    """Çıktı terimleri. Bir tanım soyutlamaya düşerse (serbest değişken) karşılaştırma anlamsızlaşır:
    mutant sahte biçimde "öldürülmüş" sayılırdı. Bu yüzden soyutlama alt küme dışı sayılır."""
    t = {ad: (cv.tanim(ad), cv.hata_kosulu(ad)) for ad in CIKTILAR}
    soyut = [u for u in cv.uyarilar if "soyutlandı" in u]
    if soyut:
        raise AltKumeDisi(f"soyutlama: {soyut}")
    return t


def farkli_mi(t1: dict, t2: dict, varsayim=()):
    """İki çıktı kümesi bir girdide ayrışıyor mu? (karşı örnek atama ya da None)"""
    kosul = z3.Or([z3.Or(t1[a][1] != t2[a][1], z3.And(z3.Not(t1[a][1]), fark(t1[a][0], t2[a][0])))
                   for a in CIKTILAR])
    s = z3.Solver()
    s.set("timeout", 60_000)
    s.add(*varsayim, kosul)
    r = s.check()
    if r == z3.unknown:
        raise RuntimeError("çözücü karar veremedi")
    return s.model() if r == z3.sat else None


# ---- test baz çizgisi ----
def _sabitler(lib):
    return sorted({int(n["value"]) for _, n in _gez(lib["statements"], [])
                   if n.get("type") == "Literal" and n["valueType"].endswith("Integer")})


def test_kumesi(lib, nullsuz=False, tohum=7):
    """Sınır değeri + null + eşit zaman damgası; ikili kapsamalı açgözlü seçim."""
    rng = random.Random(tohum)
    sab = _sabitler(lib)
    tam = sorted({c + d for c in sab for d in (-1, 0, 1)} | {0})
    pencere = [0, -1, 1, 24 * H - 1, 24 * H, 24 * H + 1]  # 0: eşit zaman damgası
    degerler = {
        "X": ([] if nullsuz else [None]) + tam,
        "Y": ([] if nullsuz else [None]) + tam,
        "B1": ([] if nullsuz else [None]) + [True, False],
        "B2": ([] if nullsuz else [None]) + [True, False],
        "T1": ([] if nullsuz else [None]) + [TABAN],
        "T2": ([] if nullsuz else [None]) + [("T1+", d) for d in pencere],
    }
    adlar = list(degerler)
    kapsanmamis = {(a, i, b, j) for a, b in itertools.combinations(adlar, 2)
                   for i in range(len(degerler[a])) for j in range(len(degerler[b]))}
    testler = []
    while kapsanmamis:
        en_iyi, en_iyi_k = None, -1
        for _ in range(60):
            aday = {a: rng.randrange(len(degerler[a])) for a in adlar}
            a, i, b, j = min(kapsanmamis)  # en az bir kapsanmamış çift; min: küme sırası süreçten sürece değişir
            aday[a], aday[b] = i, j
            k = sum((x, aday[x], y, aday[y]) in kapsanmamis for x, y in itertools.combinations(adlar, 2))
            if k > en_iyi_k:
                en_iyi, en_iyi_k = aday, k
        kapsanmamis -= {(x, en_iyi[x], y, en_iyi[y]) for x, y in itertools.combinations(adlar, 2)}
        testler.append({a: degerler[a][en_iyi[a]] for a in adlar})
    out = []
    for t in testler:
        t2 = t["T2"]
        if isinstance(t2, tuple):
            t2 = (t["T1"] if t["T1"] is not None else TABAN) + t2[1]
        out.append({f"Girdi.{a}": (t2 if a == "T2" else t[a]) for a in adlar})
    return out


def test_her_deger(lib):
    """Each-choice: her değişkenin her değeri en az bir testte (değerler döngüsel eşlenir)."""
    sab = _sabitler(lib)
    tamlar = [None] + sorted({c + d for c in sab for d in (-1, 0, 1)} | {0})
    pencere = [None, 0, -1, 1, 24 * H - 1, 24 * H, 24 * H + 1]
    alanlar = {"X": tamlar, "Y": tamlar, "B1": [None, True, False], "B2": [None, True, False],
               "T1": [None, TABAN]}
    n = max(len(v) for v in [*alanlar.values(), pencere])
    out = []
    for i in range(n):
        t = {f"Girdi.{a}": v[i % len(v)] for a, v in alanlar.items()}
        d = pencere[i % len(pencere)]
        t["Girdi.T2"] = None if d is None else (t["Girdi.T1"] if t["Girdi.T1"] is not None else TABAN) + d
        out.append(t)
    return out


def test_rastgele(n, tohum=11):
    """Sınır bilgisi olmayan rastgele küme (null olasılığı 0,2)."""
    rng = random.Random(tohum)

    def nul(f):
        return None if rng.random() < 0.2 else f()
    out = []
    for _ in range(n):
        t1 = nul(lambda: TABAN + rng.randrange(-10**9, 10**9))
        out.append({"Girdi.X": nul(lambda: rng.randint(-20, 30)), "Girdi.Y": nul(lambda: rng.randint(-20, 30)),
                    "Girdi.B1": nul(lambda: rng.random() < 0.5), "Girdi.B2": nul(lambda: rng.random() < 0.5),
                    "Girdi.T1": t1,
                    "Girdi.T2": nul(lambda: (t1 if t1 is not None else TABAN) + rng.randrange(-48 * H, 48 * H))})
    return out


def test_ciktilari(terimler, serbest, testler):
    out = []
    for atama in testler:
        a = {k: atama.get(k) for k in serbest}
        satir = []
        for ad in CIKTILAR:
            d, h = terimler[ad]
            if degerlendir(D("Boolean", F, h), a, serbest):
                satir.append("HATA")
            else:
                satir.append(degerlendir(d, a, serbest))
        out.append(tuple(satir))
    return out


# ---- K1 ----
def ozellikler():
    lib = json.loads((ELM / f"{OZELLIK}.json").read_text(encoding="utf-8"))["library"]
    return [s["name"] for s in lib["statements"]["def"] if s.get("type", "ExpressionDef") != "FunctionDef"]


def k1(mlib, oz_adlari):
    ihlaller = []
    for p in oz_adlari:
        cv = Cevirici(ELM, OZELLIK, zaman_araligi=KLINIK_ZAMAN)
        if mlib is not None:
            cv._elm[KARAR] = mlib
        s = kanitla(cv, p)
        if not s.kanitlandi:
            ihlaller.append(p)
    # ilişkisel: Sinif, X'te monoton (diğer girdiler ortak; null olmayan X'lerde)
    c1, c2 = cevirici(KARAR, mlib, "__1"), cevirici(KARAR, mlib, "__2")
    a, b = c1.tanim("Sinif"), c2.tanim("Sinif")
    x1, x2 = c1.serbest_degisken_ad("Girdi.X"), c2.serbest_degisken_ad("Girdi.X")
    s = z3.Solver()
    s.add(z3.Not(x1.nul), z3.Not(x2.nul), x1.v <= x2.v, z3.Not(a.nul), z3.Not(b.nul), a.v > b.v)
    if s.check() == z3.sat:
        ihlaller.append("G7_Monoton")
    return ihlaller


# ---- ana akış ----
def analiz():
    subprocess.run(["node", str(ARAC), "cevir", "--dir", str(CQL), "--out", str(ELM), "Girdi", KARAR, OZELLIK, TABLO],
                   check=True, capture_output=True, cwd=ARAC.parent)
    lib = json.loads((ELM / f"{KARAR}.json").read_text(encoding="utf-8"))["library"]

    cv_o = cevirici(KARAR)
    t_o = cikti_terimleri(cv_o)
    cv_t = Cevirici(ELM, TABLO, zaman_araligi=KLINIK_ZAMAN)
    t_t = cikti_terimleri(cv_t)
    if farkli_mi(t_o, t_t) is not None:
        raise SystemExit("özgün mantık karar tablosuyla eşdeğer değil: önce bunu düzeltin")
    oz = ozellikler()
    if k1(None, oz):
        raise SystemExit(f"özgün mantık özellikleri sağlamıyor: {k1(None, oz)}")

    guclu = test_kumesi(lib)
    kumeler = {"test_guclu": guclu, "test_nullsuz": test_kumesi(lib, nullsuz=True),
               "test_her_deger": test_her_deger(lib), "test_rastgele": test_rastgele(len(guclu))}
    beklenen = {k: test_ciktilari(t_o, cv_o.serbest, v) for k, v in kumeler.items()}

    sonuc = []
    for m in mutantlar(lib):
        t0 = time.perf_counter()
        kayit = {k: v for k, v in m.items() if k != "lib"}
        try:
            cv_m = cevirici(KARAR, m["lib"])
            t_m = cikti_terimleri(cv_m)
        except AltKumeDisi as e:
            kayit.update(durum="cevrilemedi", neden=str(e)[:200])
            sonuc.append(kayit)
            continue
        if farkli_mi(t_o, t_m) is None:
            kayit.update(durum="esdeger")
        else:
            kayit["durum"] = "oldurulebilir"
            serbest = {**cv_o.serbest, **cv_m.serbest}
            for k, testler in kumeler.items():
                kayit[k] = test_ciktilari(t_m, serbest, testler) != beklenen[k]
            ihl = k1(m["lib"], oz)
            kayit["k1_ihlaller"] = ihl
            kayit["K1_G"] = any(p.startswith("G") for p in ihl)
            kayit["K1_E"] = any(p.startswith("E") for p in ihl)
            kayit["K1"] = bool(ihl)
            kayit["K2_tablo"] = farkli_mi(t_t, t_m) is not None
        kayit["sure_ms"] = round((time.perf_counter() - t0) * 1000)
        sonuc.append(kayit)
    return {"test_sayisi": {k: len(v) for k, v in kumeler.items()}, "ozellikler": oz + ["G7_Monoton"],
            "mutantlar": sonuc}


def ozet(r):
    ms = r["mutantlar"]
    c = collections.Counter(m["durum"] for m in ms)
    ol = [m for m in ms if m["durum"] == "oldurulebilir"]
    print(f"Mutant: {len(ms)} | eşdeğer (Z3 kanıtı): {c['esdeger']} | çevrilemedi: {c['cevrilemedi']} | "
          f"öldürülebilir: {len(ol)}")
    print(f"Test kümeleri: {r['test_sayisi']}")
    olc = ["test_guclu", "test_nullsuz", "test_her_deger", "test_rastgele", "K1_G", "K1_E", "K1", "K2_tablo"]
    print("\n| İşleç | Öldürülebilir | " + " | ".join(olc) + " | Güçlü testten kaçıp K1'e takılan |")
    print("|---|---:|" + "---:|" * (len(olc) + 1))
    gruplar = collections.defaultdict(list)
    for m in ol:
        gruplar[m["islec"]].append(m)
    for ad, g in sorted(gruplar.items()) + [("Toplam", ol)]:
        hucre = [f"{sum(m[k] for m in g)}" for k in olc]
        kacan = sum(1 for m in g if not m["test_guclu"] and m["K1"])
        print(f"| {ad} | {len(g)} | " + " | ".join(hucre) + f" | {kacan} |")
    kacan = [m for m in ol if not m["test_nullsuz"]]
    print(f"\nNull'suz testten kaçan mutantlardan K1'in yakaladığı: {sum(m['K1'] for m in kacan)}/{len(kacan)}")
    print("\nNull'suz, each-choice ya da rastgele testten kaçan mutantlar:")
    for m in ol:
        if not (m["test_nullsuz"] and m["test_her_deger"] and m["test_rastgele"]):
            print(f"  {m['id']} {m['islec']} {m['tanim']} {m['konum']} {m['aciklama']} | nullsuz {m['test_nullsuz']:d},"
                  f" her_deger {m['test_her_deger']:d}, rastgele {m['test_rastgele']:d} | K1: {m['k1_ihlaller'] or '-'}")
    print("\nGüçlü testlerden kaçan mutantlar:")
    for m in ol:
        if not m["test_guclu"]:
            print(f"  {m['id']} {m['islec']} {m['tanim']} {m['konum']} {m['aciklama']} -> K1: {m['k1_ihlaller'] or '-'}"
                  f", K2: {m['K2_tablo']}")
    print("\nEşdeğer mutantlar:")
    for m in ms:
        if m["durum"] == "esdeger":
            print(f"  {m['id']} {m['islec']} {m['tanim']} {m['konum']} {m['aciklama']}")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", default=str(KOK / "testler" / "mutasyon_sonucu.json"))
    a = ap.parse_args()
    r = analiz()
    Path(a.json).write_text(json.dumps(r, indent=1, ensure_ascii=False, default=str), encoding="utf-8")
    ozet(r)


if __name__ == "__main__":
    main()
