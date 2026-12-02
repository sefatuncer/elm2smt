"""Çeviri doğrulaması: ELM->Z3 çevirisi ile resmi CQL motorunun diferansiyel karşılaştırması.

Her test kütüphanesi için:
  1. CQL -> ELM (resmi translator'ın JS derlemesi, ../cql2elm/cql_arac.mjs).
  2. Her tanım Z3'e çevrilir (alt küme dışı olanlar listelenir).
  3. Girdi vektörleri üretilir: null, literal sınırları +-1, zaman sınırları, rastgele ve
     çözücüden istenen modeller (Boolean sonuç için doğru/yanlış/null, diğerleri için null/null değil).
  4. Her vektör için stub Girdi kütüphanesi yazılır; resmi motor bütün tanımları değerlendirir.
  5. Aynı vektör Z3 terimine yerleştirilir; sonuçlar karşılaştırılır.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/ceviri_dogrulama.py --kutuphane OpT0 OpT1 --uyum spec|cqf-js
"""

from __future__ import annotations

import argparse
import datetime as dt
import itertools
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from elm2smt import EPOCH, AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402

KOK = Path(__file__).resolve().parent
CQL = KOK / "testler" / "cql"
ELM = KOK / "testler" / "elm"
ARAC = KOK.parent / "cql2elm" / "cql_arac.mjs"
# Üçüncü motor soyu: google/cql (Go; kendi ayrıştırıcısı, ELM kullanmaz). Derleme: ../gcql/README.md
GCQL = Path(os.environ.get("GCQL_MOTOR") or
            KOK.parent / "gcql" / ("gcql_motor.exe" if os.name == "nt" else "gcql_motor"))

# Stub Girdi kütüphanesinin arayüzü (testler/cql/Girdi.cql ile aynı olmalı).
GIRDI = {"X": "Integer", "Y": "Integer", "B1": "Boolean", "B2": "Boolean", "R": "Decimal",
         "T1": "DateTime", "T2": "DateTime"}
PARAMLAR = {"OpT1": {"Simdi": "DateTime"}}

TABAN = int((dt.datetime(2026, 1, 1, 10, 0, 0) - EPOCH).total_seconds() * 1000)
H, M, DK = 3_600_000, 60_000, 86_400_000
ZAMAN_FARKLARI = [0, 1, -1, M, -M, 30 * M, -30 * M, H, -H, H + 1, H - 1, 4 * H, 24 * H, 24 * H - 1, 24 * H + 1,
                  -24 * H, 2 * DK, 59 * M + 59_999, -(59 * M + 59_999)]



def _blaze():
    """Blaze bağdaştırıcısı (smt/blaze/blaze_motor.py); taban BLAZE_URL ortam değişkeninden."""
    sys.path.insert(0, str(KOK.parent / "blaze"))
    import blaze_motor
    return blaze_motor, os.environ.get("BLAZE_URL", "http://localhost:8081/fhir")


def motor_surumu(motor: str) -> str:
    """Kullanılan motor paketinin sürümü (cql-execution için CQLJS_MODUL ortam değişkeni dikkate alınır)."""
    if motor == "blaze":
        bm, url = _blaze()
        return bm.surum(url)
    if motor == "google-cql":
        for s in (KOK.parent / "gcql" / "go.mod").read_text(encoding="utf-8").splitlines():
            if "github.com/google/cql " in s:
                return "google/cql " + s.split()[-1].rsplit("-", 1)[-1][:7]
        return "google/cql ?"
    if motor == "cql-execution":
        yol = Path(os.environ["CQLJS_MODUL"]) if os.environ.get("CQLJS_MODUL") else ARAC.parent / "node_modules" / "cql-execution"
    else:
        yol = ARAC.parent / "node_modules" / "@cqframework" / "cql"
    return json.loads((yol / "package.json").read_text(encoding="utf-8"))["version"]

def ms_to_cql(ms: int) -> str:
    t = EPOCH + dt.timedelta(milliseconds=ms)
    # strftime("%Y") 1000'den küçük yılları glibc'de sıfırla doldurmuyor (Windows dolduruyor); elle biçimlenir.
    return (f"@{t.year:04d}-{t.month:02d}-{t.day:02d}T{t.hour:02d}:{t.minute:02d}:{t.second:02d}."
            f"{t.microsecond // 1000:03d}Z")


def cql_to_ms(s: str) -> int:
    m = re.match(r"@?(\d{4})-(\d\d)-(\d\d)T(\d\d):(\d\d):(\d\d)\.(\d{3})(Z|[+-]\d\d:\d\d)$", s)
    if not m:
        raise ValueError(f"DateTime biçimi: {s}")
    y, mo, d, h, mi, se, ms = map(int, m.groups()[:7])
    t = dt.datetime(y, mo, d, h, mi, se, ms * 1000)
    tz = m.group(8)
    if tz != "Z":
        sgn = 1 if tz[0] == "+" else -1
        t -= sgn * dt.timedelta(hours=int(tz[1:3]), minutes=int(tz[4:6]))
    return int((t - EPOCH) / dt.timedelta(milliseconds=1))


def literal(tip, val):
    if val is None:
        return f"null as {tip}"
    if tip == "Boolean":
        return "true" if val else "false"
    if tip == "Integer":
        return str(int(val))
    if tip == "Decimal":
        f = Fraction(val)
        s = f"{float(f):.8f}".rstrip("0")
        return s + "0" if s.endswith(".") else s
    if tip == "DateTime":
        return ms_to_cql(val)
    raise ValueError(tip)


def stub_girdi(atama: dict) -> str:
    satirlar = ["library Girdi version '0.1.0'"]
    for ad, tip in GIRDI.items():
        satirlar.append(f'define "{ad}": {literal(tip, atama.get("Girdi." + ad))}')
    return "\n".join(satirlar)


def cql_metni_param(kutuphane: str, atama: dict) -> str | None:
    params = PARAMLAR.get(kutuphane)
    if not params:
        return None
    metin = (CQL / f"{kutuphane}.cql").read_text(encoding="utf-8")
    for ad, tip in params.items():
        val = atama.get("param." + ad)
        dflt = "" if val is None else f" default {literal(tip, val)}"
        metin = metin.replace(f'parameter "{ad}" {tip}', f'parameter "{ad}" {tip}{dflt}')
    return metin


# ---- vektör üretimi ----
def literaller(n, acc):
    if isinstance(n, dict):
        if n.get("type") == "Literal" and n.get("valueType", "").endswith(("Integer", "Decimal")):
            acc.add(Fraction(n["value"]))
        if n.get("type") == "Quantity":
            acc.add(Fraction(str(n["value"])))
        for k, v in n.items():
            if k not in ("annotation", "signature"):
                literaller(v, acc)
    elif isinstance(n, list):
        for x in n:
            literaller(x, acc)
    return acc


def adaylar(tip, sabitler, rng):
    if tip == "Boolean":
        return [None, True, False]
    if tip == "Integer":
        s = {int(c) + d for c in sabitler for d in (-1, 0, 1) if c.denominator == 1}
        return [None, 0] + sorted(s) + [rng.randint(-5, 30) for _ in range(3)]
    if tip == "Decimal":
        s = {c + d for c in sabitler for d in (Fraction(-1, 1000), 0, Fraction(1, 1000))}
        return [None, Fraction(0)] + sorted(s) + [Fraction(rng.randint(-5000, 30000), 1000) for _ in range(3)]
    if tip == "DateTime":
        return [None] + [TABAN + d for d in ZAMAN_FARKLARI]
    raise ValueError(tip)


def tum_degiskenler(kutuphane):
    ds = {f"Girdi.{a}": t for a, t in GIRDI.items()}
    for a, t in PARAMLAR.get(kutuphane, {}).items():
        ds[f"param.{a}"] = t
    return ds


def rastgele_tamamla(atama, degiskenler, rng):
    """Tanımın kullanmadığı değişkenleri rastgele doldurur (motor çağrısı başına daha çok kapsama)."""
    tam = dict(atama)
    for ad, tip in degiskenler.items():
        if ad in tam:
            continue
        tam[ad] = rng.choice(adaylar(tip, set(), rng))
    return tam


def cozucu_vektorleri(d: D, serbest: dict, n_her=2, rng=None, hata=None):
    """Sonucun her davranışı için çözücüden model iste (null / doğru / yanlış ya da null / null değil; hata)."""
    if d.tip in ("Interval", "List"):
        return []
    hedefler = [d.nul, z3.Not(d.nul)]
    if d.tip == "Boolean":
        hedefler = [d.nul, z3.And(z3.Not(d.nul), d.v), z3.And(z3.Not(d.nul), z3.Not(d.v))]
    if hata is not None and not z3.is_false(z3.simplify(hata)):
        hedefler = [z3.And(z3.Not(hata), h) for h in hedefler] + [hata]
    vektorler = []
    for h in hedefler:
        s = z3.Solver()
        s.set("random_seed", rng.randint(0, 10_000) if rng else 0)
        s.add(h)
        for ad, x in serbest.items():  # motorun kabul edeceği değer aralıkları
            if x.tip == "Integer":
                s.add(x.v >= -1000, x.v <= 1000)
            elif x.tip == "DateTime":
                s.add(x.v >= TABAN - 400 * DK, x.v <= TABAN + 400 * DK)
            elif x.tip == "Decimal":
                s.add(z3.IsInt(x.v * 1000), x.v >= -1000, x.v <= 1000)
        for _ in range(n_her):
            if s.check() != z3.sat:
                break
            m = s.model()
            vek, engel = {}, []
            for ad, x in serbest.items():
                nul = z3.is_true(m.eval(x.nul, model_completion=True))
                engel.append(x.nul != m.eval(x.nul, model_completion=True))
                if nul:
                    vek[ad] = None
                    continue
                val = m.eval(x.v, model_completion=True)
                engel.append(x.v != val)
                if x.tip == "Boolean":
                    vek[ad] = z3.is_true(val)
                elif x.tip in ("Integer", "DateTime"):
                    vek[ad] = val.as_long()
                elif x.tip == "Decimal":
                    vek[ad] = Fraction(val.numerator_as_long(), val.denominator_as_long())
            vektorler.append(vek)
            s.add(z3.Or(engel) if engel else F)
    return vektorler


F = z3.BoolVal(False)


# ---- karşılaştırma ----
def motor_degeri(j):
    if j is None:
        return None
    t = j.get("t")
    if t == "Boolean":
        return bool(j["v"])
    if t == "Integer":
        return int(j["v"])
    if t == "Decimal":
        return Fraction(j["v"])
    if t == "String":
        return j["v"]
    if t == "DateTime":
        try:
            return cql_to_ms(j["v"])
        except ValueError:  # ör. 0001-9999 dışında bir yıl: karşılaştırılamaz değer
            return ("?", j)
    if t == "Date":
        return cql_tarih_gun(j["v"])
    return ("?", j)


def cql_tarih_gun(s: str):
    """'@2024-02-29' ya da '2024-02-29' -> 1970-01-01'den bu yana gün; tam hassasiyetli değilse ya da geçersizse
    ('?', s)."""
    m = re.fullmatch(r"@?(\d{4})-(\d\d)-(\d\d)", s)
    try:
        return dt.date(*map(int, m.groups())).toordinal() - dt.date(1970, 1, 1).toordinal()
    except (AttributeError, ValueError):
        return ("?", s)


def esit(a, b):
    if a is None or b is None:
        return a is None and b is None
    if isinstance(a, bool) or isinstance(b, bool):  # Python'da True == 1; tip ayrımı korunur
        return type(a) is type(b) and a == b
    if isinstance(a, Fraction) or isinstance(b, Fraction):
        try:
            return abs(Fraction(a) - Fraction(b)) <= Fraction(1, 10**8)
        except TypeError:
            return False
    return a == b


def motoru_calistir(kutuphane, ifadeler, vakalar, parca=200, motor="cqf-js", ek=None, ortam=None):
    """Motoru parça parça çağırır (tek süreçte binlerce derleme bellek tüketiyor).
    ek: isteğe eklenecek alanlar (ör. {"degerkumeleri": ...}; yalnız cql-execution kullanır).
    ortam: motor sürecine eklenecek ortam değişkenleri (ör. {"TZ": "UTC"}: değerlendirme saat dilimi)."""
    if motor == "blaze":  # HTTP `$cql`; girdiler ifadeye literal olarak gömülür (blaze_motor.py)
        bm, url = _blaze()
        return bm.calistir(kutuphane, ifadeler, vakalar, None, CQL, url)
    sonuc = []
    for i in range(0, len(vakalar), parca):
        istek = {"dir": str(CQL), "kutuphane": kutuphane, "ifadeler": ifadeler, "vakalar": vakalar[i:i + parca],
                 "motor": motor, **(ek or {})}
        komut = [str(GCQL)] if motor == "google-cql" else ["node", str(ARAC), "degerlendir"]
        p = subprocess.run(komut, input=json.dumps(istek), capture_output=True,
                           text=True, encoding="utf-8", cwd=ARAC.parent,
                           env={**os.environ, **ortam} if ortam else None)
        if p.returncode != 0 or "@@SONUC@@" not in p.stdout:
            raise RuntimeError(p.stderr[-2000:])
        sonuc.extend(json.loads(p.stdout.split("@@SONUC@@", 1)[1]))
    return sonuc


def dogrula(kutuphane: str, tohum: int, n_rastgele: int, uyum: str = "spec", motor: str = "cqf-js"):
    # Her koşu kendi ELM dizinine çevirir: paralel koşular aynı dosyaya yazıp okumasın.
    elm_dizini = Path(tempfile.mkdtemp(prefix="elm_dogrulama_"))
    try:
        return _dogrula(elm_dizini, kutuphane, tohum, n_rastgele, uyum, motor)
    finally:
        shutil.rmtree(elm_dizini, ignore_errors=True)


def _dogrula(elm_dizini, kutuphane, tohum, n_rastgele, uyum, motor):
    rng = random.Random(tohum)
    subprocess.run(["node", str(ARAC), "cevir", "--dir", str(CQL), "--out", str(elm_dizini), "Girdi", kutuphane],
                   check=True, capture_output=True, cwd=ARAC.parent)
    elm = json.loads((elm_dizini / f"{kutuphane}.json").read_text(encoding="utf-8"))["library"]
    degiskenler = tum_degiskenler(kutuphane)

    terimler, disi = {}, {}
    vektorler = []
    for s in elm["statements"]["def"]:
        ad = s["name"]
        if s.get("type") == "FunctionDef":
            continue
        cv = Cevirici(elm_dizini, kutuphane, uyum=uyum)
        try:
            d = cv.tanim(ad)
        except AltKumeDisi as e:
            disi[ad] = str(e)
            continue
        terimler[ad] = (d, cv.serbest, cv.hata_kosulu(ad))
        sabitler = literaller(s["expression"], set())
        kullanilan = {a: x.tip for a, x in cv.serbest.items()}
        # sistematik: kullanılan değişkenlerin aday kümelerinin kartezyen çarpımı (sınırlı)
        listeler = [[(a, v) for v in adaylar(t, sabitler, rng)] for a, t in kullanilan.items()]
        carpim = list(itertools.product(*listeler))
        if len(carpim) > 400:
            carpim = rng.sample(carpim, 400)
        for c in carpim:
            vektorler.append(rastgele_tamamla(dict(c), degiskenler, rng))
        for v in cozucu_vektorleri(d, cv.serbest, rng=rng, hata=terimler[ad][2]):
            vektorler.append(rastgele_tamamla(v, degiskenler, rng))
    for _ in range(n_rastgele):
        vektorler.append(rastgele_tamamla({}, degiskenler, rng))

    # yinelenenleri at
    gorulen, essiz = set(), []
    for v in vektorler:
        k = tuple(sorted((a, str(x)) for a, x in v.items()))
        if k not in gorulen:
            gorulen.add(k)
            essiz.append(v)

    vakalar = []
    for i, v in enumerate(essiz):
        kaynak = {"Girdi": stub_girdi(v)}
        pm = cql_metni_param(kutuphane, v)
        if pm:
            kaynak[kutuphane] = pm
        vakalar.append({"id": str(i), "kaynaklar": kaynak})
    ifadeler = list(terimler)
    sonuc = motoru_calistir(kutuphane, ifadeler, vakalar, motor=motor)

    rapor = {ad: {"vektor": 0, "uyusmazlik": 0, "tur": {}, "ornekler": []} for ad in ifadeler}
    motor_hatalari = []
    for v, r in zip(essiz, sonuc):
        if r["hata"]:
            motor_hatalari.append({"vektor": {a: str(x) for a, x in v.items()}, "hata": r["hata"]})
            continue
        for ad in ifadeler:
            d, serbest, hata = terimler[ad]
            mj = r["degerler"].get(ad)
            if isinstance(mj, dict) and mj.get("t") == "DERLEME":  # motor tanımı ayrıştıramıyor (google-cql)
                rapor[ad]["desteksiz"] = rapor[ad].get("desteksiz", 0) + 1
                continue
            atama = {a: v.get(a) for a in serbest}
            z_hata = degerlendir(D("Boolean", F, hata), atama, serbest)
            m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
            rapor[ad]["vektor"] += 1
            if z_hata or m_hata:
                rapor[ad]["hata_vakasi"] = rapor[ad].get("hata_vakasi", 0) + int(m_hata)
                z, beklenen = ("HATA" if z_hata else "değer"), ("HATA" if m_hata else str(mj))
                ok = z_hata == m_hata
            else:
                beklenen = motor_degeri(mj)
                z = degerlendir(d, atama, serbest)
                ok = esit(z, beklenen)
            if not ok:
                tur = ("z3_hata_motor_deger" if z_hata and not m_hata else
                       "z3_deger_motor_hata" if m_hata and not z_hata else "deger_farki")
                rapor[ad]["tur"][tur] = rapor[ad]["tur"].get(tur, 0) + 1
                rapor[ad]["uyusmazlik"] += 1
                if sum(1 for o in rapor[ad]["ornekler"] if o["tur"] == tur) < (25 if tur == "deger_farki" else 3):
                    rapor[ad]["ornekler"].append({"tur": tur,
                        "girdi": {a: (ms_to_cql(x) if serbest[a].tip == "DateTime" and x is not None else str(x))
                                  for a, x in atama.items()},
                        "z3": str(z), "motor": str(mj)})
    return {"kutuphane": kutuphane, "uyum": uyum, "motor": motor, "motor_surumu": motor_surumu(motor),
            "vaka_sayisi": len(essiz), "tanimlar": rapor, "alt_kume_disi": disi,
            "motor_hatalari": motor_hatalari[:5], "motor_hata_sayisi": len(motor_hatalari)}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--kutuphane", nargs="+", default=["OpT0", "OpT1"])
    ap.add_argument("--tohum", type=int, default=1)
    ap.add_argument("--rastgele", type=int, default=100)
    ap.add_argument("--uyum", default="spec", choices=["spec", "cqf-js"])
    ap.add_argument("--motor", default="cqf-js", choices=["cqf-js", "cql-execution", "google-cql"])
    ap.add_argument("--json", default=None)
    ap.add_argument("--sifir-bekle", action="store_true",
                    help="uyuşmazlık, motor hatası ya da alt küme dışı tanım varsa 1 koduyla çık (CI için)")
    a = ap.parse_args()
    a.json = a.json or str(KOK / "testler" / f"dogrulama_sonucu_{a.motor}_{a.uyum}.json")
    tum = [dogrula(k, a.tohum, a.rastgele, a.uyum, a.motor) for k in a.kutuphane]
    Path(a.json).write_text(json.dumps(tum, indent=1, ensure_ascii=False), encoding="utf-8")
    for r in tum:
        toplam = sum(x["vektor"] for x in r["tanimlar"].values())
        hata = sum(x["uyusmazlik"] for x in r["tanimlar"].values())
        print(f"== {r['kutuphane']} [motor {r['motor']}, uyum {r['uyum']}]: {r['vaka_sayisi']} vaka, {len(r['tanimlar'])} tanım, "
              f"{toplam} karşılaştırma, {hata} uyuşmazlık, motor hatası {r['motor_hata_sayisi']}")
        for ad, x in r["tanimlar"].items():
            if x["uyusmazlik"]:
                print(f"  ! {ad}: {x['uyusmazlik']}/{x['vektor']} {x['tur']}  örnek: {x['ornekler'][0]}")
        for ad, e in r["alt_kume_disi"].items():
            print(f"  - alt küme dışı: {ad}: {e}")
        for h in r["motor_hatalari"][:2]:
            print(f"  motor hatası: {h['hata'][:200]}")
    if a.sifir_bekle:
        kusur = sum(sum(x["uyusmazlik"] for x in r["tanimlar"].values()) + r["motor_hata_sayisi"]
                    + len(r["alt_kume_disi"]) for r in tum)
        if kusur:
            sys.exit(f"--sifir-bekle: {kusur} uyuşmazlık / motor hatası / alt küme dışı tanım")


if __name__ == "__main__":
    main()
