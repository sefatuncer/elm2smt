"""T2/T3 çeviri doğrulaması: demet listeleri, liste işlemleri, Code/değer kümesi, sorgular ve aralık ilişkileri.

ceviri_dogrulama.py'nin yapısal girdili karşılığıdır. Stub `Girdi3` kütüphanesi (testler/cql/Girdi3.cql) skalerler,
bir Code, bir Integer listesi ve bir demet listesi içerir. Her vaka bu kütüphanenin literal değerli bir kopyasıdır.

Vektörler:
- yanlı rastgele: değer kümeleri liste içi yinelenen değerleri, null alanları ve boş listeleri kapsar;
- çözücü modelleri: her tanım için sonucun null / doğru / yanlış (ya da null / null değil) ve hata durumları.

Değer kümesi üyeliği yalnız cql-execution'da karşılaştırılır: @cqframework/cql 5.8.0'ın JS derlemesi bir
terminoloji sağlayıcısı oluşturma arayüzü sunmuyor.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/ceviri_dogrulama_t23.py --motor cqf-js|cql-execution --uyum spec|cqf-js
"""

from __future__ import annotations

import argparse
import json
import random
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceviri_dogrulama import ARAC, CQL, TABAN, motor_surumu, ZAMAN_FARKLARI, cql_to_ms, motoru_calistir, ms_to_cql  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici, D, degerlendir, dize_py  # noqa: E402

KOK = Path(__file__).resolve().parent
KUTUPHANE, GIRDI = "OpT3", "Girdi3"
K = 3  # sembolik liste boyu (çevirici k) ve stub listelerin en çok boyu
CS1, CS2 = "http://example.org/cs1", "http://example.org/cs2"
DEGERKUMELERI = {"http://example.org/vs1": [(CS1, "a"), (CS2, "b")]}
SISTEMLER, KODLAR = (CS1, CS2), ("a", "b", "c")
VS_TANIMLARI = {"KDegerKumesinde", "OKodVS", "OKodVSDeger"}  # yalnız cql-execution
H, M = 3_600_000, 60_000


# ---- yapısal vektör <-> çevirici ataması <-> stub CQL ----
def atamaya(vek: dict) -> dict:
    """Yapısal vektörü çeviricinin skaler serbest değişken adlarına düzleştirir (mevcut olmayan elemanlar
    varsayılan değer alır; değerlendirmede etkisizdir)."""
    p = f"{GIRDI}."
    a = {p + "X": vek["X"], p + "Y": vek["Y"], p + "T1": vek["T1"], p + "T2": vek["T2"]}

    def kod(on, k):
        a[on + ".system"] = k[0] if k else CS1
        a[on + ".code"] = k[1] if k else None

    kod(p + "K", vek["K"])
    a[p + "L#n"] = len(vek["L"])
    for i in range(K):
        a[f"{p}L[{i}]"] = vek["L"][i] if i < len(vek["L"]) else None
    a[p + "Olcumler#n"] = len(vek["Olcumler"])
    for i in range(K):
        o = vek["Olcumler"][i] if i < len(vek["Olcumler"]) else {"deger": None, "zaman": None, "kod": None}
        a[f"{p}Olcumler[{i}].deger"] = o["deger"]
        a[f"{p}Olcumler[{i}].zaman"] = o["zaman"]
        kod(f"{p}Olcumler[{i}].kod", o["kod"])
    return a


def _lit(tip, v):
    if v is None:
        return f"null as {tip}"
    if tip == "Integer":
        return str(v)
    if tip == "DateTime":
        return ms_to_cql(v)
    if tip == "Code":
        return f"Code {{ code: '{v[1]}', system: '{v[0]}' }}"
    raise ValueError(tip)


def stub(vek: dict) -> str:
    ls = ", ".join(_lit("Integer", x) for x in vek["L"])
    os_ = ", ".join(f"Tuple {{ deger: {_lit('Integer', o['deger'])}, zaman: {_lit('DateTime', o['zaman'])}, "
                    f"kod: {_lit('Code', o['kod'])} }}" for o in vek["Olcumler"])
    return "\n".join([
        f"library {GIRDI} version '0.1.0'",
        f'define "X": {_lit("Integer", vek["X"])}',
        f'define "Y": {_lit("Integer", vek["Y"])}',
        f'define "T1": {_lit("DateTime", vek["T1"])}',
        f'define "T2": {_lit("DateTime", vek["T2"])}',
        f'define "K": {_lit("Code", vek["K"])}',
        f'define "L": List<Integer> {{ {ls} }}',
        f'define "Olcumler": List<Tuple {{ deger Integer, zaman DateTime, kod Code }}> {{ {os_} }}',
    ])


# ---- vektör üretimi ----
TAM = [None, -1, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10]
ZAMAN = [None] + [TABAN + d for d in ZAMAN_FARKLARI]
KODLAR_ADAY = [None, (CS1, "a"), (CS1, "b"), (CS2, "b"), (CS2, "a"), (CS1, "c")]


def rastgele(rng: random.Random) -> dict:
    def tam():
        return rng.choice(TAM) if rng.random() < 0.85 else rng.randint(-3, 12)

    return {
        "X": tam(), "Y": tam(), "T1": rng.choice(ZAMAN), "T2": rng.choice(ZAMAN), "K": rng.choice(KODLAR_ADAY),
        "L": [rng.choice([None, 0, 1, 3, 5, 7, 7, tam()]) for _ in range(rng.randint(0, K))],
        "Olcumler": [{"deger": rng.choice([None, 4, 5, 6, 8, 9, 9]), "zaman": rng.choice(ZAMAN),
                      "kod": rng.choice(KODLAR_ADAY)} for _ in range(rng.randint(0, K))],
    }


def _ortam(s: z3.Solver, serbest: dict, kisitlar):
    s.add(*kisitlar)
    for ad, x in serbest.items():
        if x.tip == "Integer" and not ad.endswith("#n"):
            s.add(x.v >= -1000, x.v <= 1000)
        elif x.tip == "DateTime":
            s.add(x.v >= TABAN - 400 * 86_400_000, x.v <= TABAN + 400 * 86_400_000)
        elif x.tip == "String":
            secenek = SISTEMLER if ad.endswith(".system") else KODLAR
            s.add(z3.Or([x.v == z3.StringVal(c) for c in secenek]))


def _modelden(m, serbest: dict) -> dict:
    """Çözücü modelini yapısal vektöre çevir (modelde olmayan değişkenler rastgele değil, varsayılan alır)."""
    def oku(ad, tip):
        x = serbest.get(f"{GIRDI}.{ad}")
        if x is None:
            return None
        if z3.is_true(m.eval(x.nul, model_completion=True)):
            return None
        v = m.eval(x.v, model_completion=True)
        return dize_py(v) if tip == "String" else v.as_long()

    def kod(on):
        if f"{GIRDI}.{on}.code" not in serbest:
            return None
        c = oku(on + ".code", "String")
        return None if c is None else (oku(on + ".system", "String") or CS1, c)

    def boy(ad):
        n = oku(ad + "#n", "Integer")
        return 0 if n is None else n

    return {
        "X": oku("X", "Integer"), "Y": oku("Y", "Integer"), "T1": oku("T1", "Integer"), "T2": oku("T2", "Integer"),
        "K": kod("K"),
        "L": [oku(f"L[{i}]", "Integer") for i in range(boy("L"))],
        "Olcumler": [{"deger": oku(f"Olcumler[{i}].deger", "Integer"), "zaman": oku(f"Olcumler[{i}].zaman", "Integer"),
                      "kod": kod(f"Olcumler[{i}].kod")} for i in range(boy("Olcumler"))],
    }


def cozucu_vektorleri(d: D, cv: Cevirici, hata, rng, n_her=3):
    if d.tip == "Boolean":
        hedefler = [d.nul, z3.And(z3.Not(d.nul), d.v), z3.And(z3.Not(d.nul), z3.Not(d.v))]
    elif d.tip == "List":
        say = z3.Sum([z3.If(m, 1, 0) for m, _ in d.v]) if d.v else z3.IntVal(0)
        hedefler = [say == i for i in range(K + 1)]
    else:
        hedefler = [d.nul, z3.Not(d.nul)]
    if not z3.is_false(z3.simplify(hata)):
        hedefler = [z3.And(z3.Not(hata), h) for h in hedefler] + [hata]
    out = []
    for h in hedefler:
        s = z3.Solver()
        s.set("random_seed", rng.randint(0, 10_000))
        _ortam(s, cv.serbest, cv.kisitlar)
        s.add(h)
        for _ in range(n_her):
            if s.check() != z3.sat:
                break
            m = s.model()
            out.append(_modelden(m, cv.serbest))
            engel = [x.nul != m.eval(x.nul, model_completion=True) for x in cv.serbest.values()]
            engel += [x.v != m.eval(x.v, model_completion=True) for x in cv.serbest.values()]
            s.add(z3.Or(engel))
    return out


def tamamla(vek: dict, serbest: dict, rng) -> dict:
    """Çözücü vektöründe tanımın kullanmadığı alanları rastgele doldur (kullanılanlara dokunma)."""
    r = rastgele(rng)
    anahtar = {"X": "X", "Y": "Y", "T1": "T1", "T2": "T2", "K": "K.code", "L": "L#n", "Olcumler": "Olcumler#n"}
    return {k: (v if f"{GIRDI}.{anahtar[k]}" in serbest else r[k]) for k, v in vek.items()}


# ---- normalleştirme ve karşılaştırma ----
def normal_z3(v):
    if isinstance(v, list):
        return ("List", tuple(normal_z3(x) for x in v))
    if isinstance(v, dict):
        return ("Tuple", tuple((k, normal_z3(x)) for k, x in sorted(v.items())))
    return v  # bool, int (Integer ve DateTime ms), Fraction, ("Code", sistem, kod), str, None


def normal_motor(j):
    if j is None:
        return None
    t = j.get("t")
    if t == "Boolean":
        return bool(j["v"])
    if t in ("Integer", "Long"):
        return int(j["v"])
    if t == "Decimal":
        return Fraction(j["v"])
    if t == "String":
        return j["v"]
    if t == "DateTime":
        return cql_to_ms(j["v"])
    if t == "List":
        return ("List", tuple(normal_motor(x) for x in j["v"]))
    if t == "Tuple":
        return ("Tuple", tuple((k, normal_motor(x)) for k, x in sorted(j["v"].items())))
    if t == "Code":
        return ("Code", j.get("system"), j.get("code"))
    return ("?", json.dumps(j, ensure_ascii=False)[:200])


def esit(a, b):
    if a is None or b is None:
        return a is None and b is None
    if isinstance(a, bool) or isinstance(b, bool):
        return type(a) is type(b) and a == b
    if isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction)):
        return abs(Fraction(a) - Fraction(b)) <= Fraction(1, 10**8)
    if isinstance(a, tuple) and isinstance(b, tuple):
        return len(a) == len(b) and all(esit(x, y) for x, y in zip(a, b))
    return a == b


# ---- ana akış ----
def dogrula(tohum: int, n_rastgele: int, uyum: str, motor: str):
    rng = random.Random(tohum)
    # Her koşu kendi ELM dizinine çevirir: paralel koşular aynı dosyaya yazıp okumasın.
    elm_dizini = Path(tempfile.mkdtemp(prefix="elm_t23_"))
    try:
        return _dogrula(elm_dizini, rng, n_rastgele, uyum, motor)
    finally:
        shutil.rmtree(elm_dizini, ignore_errors=True)


def _dogrula(elm_dizini, rng, n_rastgele, uyum, motor):
    subprocess.run(["node", str(ARAC), "cevir", "--dir", str(CQL), "--out", str(elm_dizini), GIRDI, KUTUPHANE],
                   check=True, capture_output=True, cwd=ARAC.parent)
    elm = json.loads((elm_dizini / f"{KUTUPHANE}.json").read_text(encoding="utf-8"))["library"]

    terimler, disi, vektorler = {}, {}, []
    for s in elm["statements"]["def"]:
        ad = s["name"]
        if s.get("type") == "FunctionDef" or (motor == "cqf-js" and ad in VS_TANIMLARI):
            continue
        cv = Cevirici(elm_dizini, KUTUPHANE, soyut=(GIRDI,), uyum=uyum, k=K, degerkumeleri=DEGERKUMELERI)
        try:
            d = cv.tanim(ad)
        except AltKumeDisi as e:
            disi[ad] = str(e)
            continue
        hata = cv.hata_kosulu(ad)
        terimler[ad] = (d, cv.serbest, hata)
        vektorler += [tamamla(v, cv.serbest, rng) for v in cozucu_vektorleri(d, cv, hata, rng)]
    vektorler += [rastgele(rng) for _ in range(n_rastgele)]

    gorulen, essiz = set(), []
    for v in vektorler:
        k = json.dumps(v, sort_keys=True)
        if k not in gorulen:
            gorulen.add(k)
            essiz.append(v)

    vakalar = [{"id": str(i), "kaynaklar": {GIRDI: stub(v)}} for i, v in enumerate(essiz)]
    ifadeler = list(terimler)
    ek = {"degerkumeleri": {u: [list(x) for x in ks] for u, ks in DEGERKUMELERI.items()}}
    sonuc = motoru_calistir(KUTUPHANE, ifadeler, vakalar, motor=motor, ek=ek)

    rapor = {ad: {"vektor": 0, "uyusmazlik": 0, "tur": {}, "ornekler": []} for ad in ifadeler}
    motor_hatalari = []
    for v, r in zip(essiz, sonuc):
        if r["hata"]:
            motor_hatalari.append({"vektor": v, "hata": r["hata"]})
            continue
        atama_tam = atamaya(v)
        for ad in ifadeler:
            d, serbest, hata = terimler[ad]
            atama = {a: atama_tam[a] for a in serbest}
            mj = r["degerler"].get(ad)
            if isinstance(mj, dict) and mj.get("t") == "DERLEME":  # motor tanımı ayrıştıramıyor (google-cql)
                rapor[ad]["desteksiz"] = rapor[ad].get("desteksiz", 0) + 1
                continue
            z_hata = degerlendir(D("Boolean", z3.BoolVal(False), hata), atama, serbest)
            m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
            rapor[ad]["vektor"] += 1
            if z_hata or m_hata:
                ok = z_hata == m_hata
                z, m = ("HATA" if z_hata else "değer"), ("HATA" if m_hata else mj)
            else:
                z, m = normal_z3(degerlendir(d, atama, serbest)), normal_motor(mj)
                ok = esit(z, m)
            if not ok:
                tur = ("z3_hata_motor_deger" if z_hata and not m_hata else
                       "z3_deger_motor_hata" if m_hata and not z_hata else "deger_farki")
                x = rapor[ad]
                x["tur"][tur] = x["tur"].get(tur, 0) + 1
                x["uyusmazlik"] += 1
                if sum(1 for o in x["ornekler"] if o["tur"] == tur) < 10:
                    x["ornekler"].append({"tur": tur, "girdi": v, "z3": repr(z), "motor": repr(m)})
                x.setdefault("hepsi", []).append([tur, v, repr(z), repr(m)])  # sınıflama için (siniflandir_t23.py)
    return {"kutuphane": KUTUPHANE, "uyum": uyum, "motor": motor, "motor_surumu": motor_surumu(motor),
            "vaka_sayisi": len(essiz), "tanimlar": rapor,
            "alt_kume_disi": disi, "motor_hatalari": motor_hatalari[:5], "motor_hata_sayisi": len(motor_hatalari)}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--tohum", type=int, default=1)
    ap.add_argument("--rastgele", type=int, default=2500)
    ap.add_argument("--uyum", default="spec", choices=["spec", "cqf-js"])
    ap.add_argument("--motor", default="cqf-js", choices=["cqf-js", "cql-execution", "google-cql"])
    ap.add_argument("--json", default=None)
    a = ap.parse_args()
    a.json = a.json or str(KOK / "testler" / f"dogrulama_t23_{a.motor}_{a.uyum}.json")
    r = dogrula(a.tohum, a.rastgele, a.uyum, a.motor)
    Path(a.json).write_text(json.dumps(r, indent=1, ensure_ascii=False, default=str), encoding="utf-8")
    toplam = sum(x["vektor"] for x in r["tanimlar"].values())
    hata = sum(x["uyusmazlik"] for x in r["tanimlar"].values())
    print(f"== {r['kutuphane']} [motor {r['motor']} {r['motor_surumu']}, uyum {r['uyum']}]: {r['vaka_sayisi']} vaka, {len(r['tanimlar'])} tanım, "
          f"{toplam} karşılaştırma, {hata} uyuşmazlık, motor hatası {r['motor_hata_sayisi']}")
    for ad, x in r["tanimlar"].items():
        if x["uyusmazlik"]:
            print(f"  ! {ad}: {x['uyusmazlik']}/{x['vektor']} {x['tur']}  örnek: {x['ornekler'][0]}")
    for ad, e in r["alt_kume_disi"].items():
        print(f"  - alt küme dışı: {ad}: {e}")
    for h in r["motor_hatalari"][:2]:
        print(f"  motor hatası: {h['hata'][:300]}")


if __name__ == "__main__":
    main()
