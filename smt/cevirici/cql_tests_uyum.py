"""Resmi cql-tests paketiyle çevirici uyum ölçümü.

Her test için:
  1. cql-to-elm (5.8.0) test ifadesini (E) ve beklenen çıktıyı (O) ayrı kütüphanelere çevirir.
  2. Çevirici E'yi kabul ederse test "alt kümede" sayılır. E'nin sonucu (değer ya da çalışma zamanı
     hatası) Z3 ile sabitlenir; beklenen çıktı O da çeviriciyle değerlendirilir ve ikisi karşılaştırılır.
     invalid="true" testlerinde beklenen sonuç çalışma zamanı hatasıdır.
  3. Bağlam için aynı testler iki motorda da koşulur (motor(E) ile motor(O) karşılaştırılır).

Kullanım (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/cql_tests_uyum.py --paket <cql-tests>/tests/cql [--is 4]
Çıktı: cevirici/testler/cql_tests_uyum.json (test başına kayıt) ve stdout'a Markdown özet.
"""

from __future__ import annotations

import argparse
import collections
import json
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from elm2smt import ADIM, AltKumeDisi, Cevirici, D, _python, _somut_bool  # noqa: E402

KOK = Path(__file__).resolve().parent
NODE_ARAC = KOK.parent / "cql2elm" / "testpaketi.mjs"
NS = {"t": "http://hl7.org/fhirpath/tests"}
TOLERANS = Fraction(1, 10**8)  # CQL Decimal hassasiyeti (8 hane); bölme yuvarlaması modellenmiyor


def _surum(s):
    return tuple(int(x) for x in s.split("."))


def uygulanir(t, hedef):
    alt = _surum(t["surum"]) if t["surum"] else (1, 0)
    ust = _surum(t["surum_bitis"]) if t["surum_bitis"] else (99,)
    return alt <= hedef <= ust


def testleri_oku(dizin: Path):
    testler = []
    for f in sorted(dizin.glob("*.xml")):
        kok = ET.parse(f).getroot()
        for g in kok.findall("t:group", NS):
            for t in g.findall("t:test", NS):
                e = t.find("t:expression", NS)
                o = t.find("t:output", NS)
                testler.append({
                    "id": f"C{len(testler) + 1:04d}", "dosya": f.stem, "grup": g.get("name"), "ad": t.get("name"),
                    "ifade": (e.text or "").strip(), "gecersiz": e.get("invalid"),
                    "cikti": (o.text or "").strip() if o is not None else None,
                    "surum": t.get("version") or g.get("version"), "surum_bitis": t.get("versionTo"),
                })
    return testler


# ---- motor koşusu (Node) ----
def node_kos(testler, elm_dizini: Path, is_sayisi=4, parca=120):
    girdiler = [{"id": t["id"], "E": t["ifade"], "O": t["cikti"] if t["gecersiz"] is None else None} for t in testler]
    parcalar = [girdiler[i:i + parca] for i in range(0, len(girdiler), parca)]
    gecici = Path(tempfile.mkdtemp(prefix="cqltests_"))

    def kos(i_p):
        i, p = i_p
        g, c = gecici / f"g{i}.json", gecici / f"c{i}.json"
        g.write_text(json.dumps(p), encoding="utf-8")
        r = subprocess.run(["node", str(NODE_ARAC), "--girdi", str(g), "--elm", str(elm_dizini), "--cikti", str(c)],
                           cwd=NODE_ARAC.parent, capture_output=True, text=True, encoding="utf-8")
        if r.returncode != 0 or not c.exists():
            raise RuntimeError(f"node parça {i}: {r.stderr[-2000:]}")
        print(f"  parça {i + 1}/{len(parcalar)} tamam", file=sys.stderr, flush=True)
        return json.loads(c.read_text(encoding="utf-8"))

    try:
        with ThreadPoolExecutor(is_sayisi) as ex:
            sonuc = [s for parca_sonuc in ex.map(kos, enumerate(parcalar)) for s in parca_sonuc]
    finally:
        shutil.rmtree(gecici, ignore_errors=True)
    return {s["id"]: s for s in sonuc}


# ---- çevirici değerlendirmesi ----
class UfSoyut(Exception):
    """İfade yorumlanmamış fonksiyonla (Upper, Lower, Matches, ...) çevrildi: değer somut değil, test karşılaştırılmaz."""


def cevirici_degeri(elm_dizini, kutuphane, tanim):
    """{'t': 'HATA'} | {'t': 'DEGER', 'v': normal_deger}. AltKumeDisi dışarı fırlar."""
    cv = Cevirici(elm_dizini, kutuphane, soyut=())
    d = cv.tanim(tanim)
    if cv._uf:
        raise UfSoyut(", ".join(sorted({a[0] for a in cv._uf})))
    if cv.serbest:
        # Çevrilemeyen sorgu soyutlanmış olabilir: asıl nedeni raporla.
        soyut = [u.split(": ", 1)[1] for u in cv.uyarilar if "soyutlandı" in u]
        raise AltKumeDisi(f"sorgu soyutlandı: {soyut[0]}" if soyut else f"serbest değişken: {sorted(cv.serbest)}")
    hata = z3.simplify(cv.hata_kosulu(tanim))
    if z3.is_true(hata):
        return {"t": "HATA"}
    if not z3.is_false(hata):
        raise RuntimeError(f"hata koşulu sabitlenmedi: {hata}")
    return {"t": "DEGER", "v": normal_z3(d)}


def _kapali(a, ac, b, bc, tip):
    """Kesikli nokta tiplerinde açık sınırı kapalıya çevir (CQL aralık eşitliği bu biçimde karşılaştırır)."""
    if tip in ADIM:
        if a is not None and not ac:
            a, ac = a + ADIM[tip], True
        if b is not None and not bc:
            b, bc = b - ADIM[tip], True
    return ("Interval", a, ac, b, bc)


def normal_z3(d: D):
    """Serbest değişkensiz sembolik değeri normal biçime çevir (motor normal biçimiyle aynı kalıplar)."""
    if d.tip in ("ValueSet", "CodeSystem"):
        raise AltKumeDisi(f"çıktı tipi: {d.tip}")
    if _somut_bool(d.nul, []):
        return None
    if d.tip == "Interval":
        lo, hi, lc, hc = d.v
        return _kapali(normal_z3(lo), lc, normal_z3(hi), hc, d.nokta)
    if d.tip == "List":
        return ("List", tuple(normal_z3(e) for m, e in d.v if _somut_bool(m, [])))
    if d.tip == "Tuple":
        return ("Tuple", tuple((k, normal_z3(v)) for k, v in sorted(d.v.items())))
    if d.tip == "Code":
        _, sistem, kod = _python(d, [])
        return ("Code", kod, sistem)
    if d.tip == "Quantity":
        return ("Quantity", _python(d, []), d.birim)
    if d.tip == "Any":
        raise AltKumeDisi("tipsiz null olmayan değer")
    return _python(d, [])


# ---- motor değerlerinin normalleştirilmesi ----
def _zaman(s: str):
    """Tam hassasiyetli DateTime metnini UTC ms'ye çevir; değilse metni olduğu gibi döndür."""
    try:
        m = s.lstrip("@")
        if "T" in m and len(m) >= 23 and m[19] == ".":
            dt = datetime.fromisoformat(m.replace("Z", "+00:00"))
            if dt.tzinfo is None:
                return ("DT_YEREL", m)
            return int((dt - datetime(1970, 1, 1, tzinfo=timezone.utc)).total_seconds() * 1000)
    except ValueError:
        pass
    return ("METIN", s)


class Karsilastirilamaz(Exception):
    pass


def normal_motor(j):
    if j is None:
        return None
    t = j.get("t")
    if t in ("HATA", "MOTOR_HATASI"):
        return (t,)
    if t == "BILINMIYOR":
        raise Karsilastirilamaz(j.get("v"))
    if t == "Boolean":
        return bool(j["v"])
    if t in ("Integer", "Long", "Decimal"):
        return Fraction(str(j["v"]))
    if t == "String":
        return j["v"]
    if t == "DateTime":
        return _zaman(j["v"])
    if t in ("Date", "Time"):
        return (t, j["v"])
    if t == "Quantity":
        return ("Quantity", Fraction(str(j["v"])), j.get("u"))
    if t == "Interval":
        lo, hi = normal_motor(j["low"]), normal_motor(j["high"])
        # Nokta tipi sınırın etiketinden. Not: cql-execution sınır sayılarını tipsiz verir ("Integer"
        # etiketi), bu yüzden onun Decimal aralıkları Integer adımıyla kapatılır (E ve O için aynı).
        bt = (j["low"] or j["high"] or {}).get("t")
        tip = {"Integer": "Integer", "Long": "Integer", "Decimal": "Decimal"}.get(bt)
        if bt == "DateTime":
            tip = "DateTime" if all(isinstance(x, int) or x is None for x in (lo, hi)) else None
        return _kapali(lo, j["lowClosed"], hi, j["highClosed"], tip)
    if t == "List":
        return ("List", tuple(normal_motor(x) for x in j["v"]))
    if t == "Tuple" and isinstance(j["v"], dict):
        return ("Tuple", tuple((k, normal_motor(v)) for k, v in sorted(j["v"].items())))
    if t == "Code" and "code" in j:
        return ("Code", j.get("code"), j.get("system"), j.get("version"), j.get("display"))
    if t == "Concept" and "codes" in j:
        return ("Concept", tuple(normal_motor(x) for x in j["codes"]), j.get("display"))
    if t == "YOK":
        raise Karsilastirilamaz("sonuç yok")
    return (t, j.get("v"))  # cqf-js yapısal değerleri: toString metni


def esit(a, b):
    """Normal değerlerin eşitliği; sayılarda 10^-8 tolerans."""
    if isinstance(a, bool) or isinstance(b, bool):
        return a is b if isinstance(a, bool) and isinstance(b, bool) else False
    if isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction)):
        return abs(Fraction(a) - Fraction(b)) <= TOLERANS
    if isinstance(a, tuple) and isinstance(b, tuple):
        return len(a) == len(b) and all(esit(x, y) for x, y in zip(a, b))
    return a == b


# ---- sınıflama ----
def cevirici_sinifi(t, n, elm_dizini):
    """Döndürür: (sinif, ayrinti). Sınıflar: anlamsal_test, surum_disi, cql_to_elm_hatasi, alt_kume_disi,
    uf_soyut (yorumlanmamış fonksiyonla çevrildi; somut değer yok), istisna, gecti, kaldi, cikti_cevrilemedi."""
    if t["gecersiz"] == "semantic":
        return "anlamsal_test", None
    if n["ceviri"].get("E"):
        return "cql_to_elm_hatasi", n["ceviri"]["E"][0][:200]
    try:
        r = cevirici_degeri(elm_dizini, f"{t['id']}E", "E")
    except AltKumeDisi as e:
        return "alt_kume_disi", str(e)[:200]
    except UfSoyut as e:
        return "uf_soyut", str(e)[:200]
    except Exception as e:  # çevirici kusuru: raporlanır, sessizce yutulmaz
        return "istisna", f"{type(e).__name__}: {e}"[:300]
    if t["gecersiz"] == "true":
        return ("gecti", None) if r["t"] == "HATA" else ("kaldi", {"beklenen": "HATA", "cevirici": repr(r)})
    if n["ceviri"].get("O"):
        return "cikti_cevrilemedi", n["ceviri"]["O"][0][:200]
    try:
        o = cevirici_degeri(elm_dizini, f"{t['id']}O", "O")
    except AltKumeDisi as e:
        return "cikti_cevrilemedi", "alt küme dışı: " + str(e)[:200]
    except Exception as e:
        return "istisna", f"çıktı: {type(e).__name__}: {e}"[:300]
    if r["t"] == "DEGER" and o["t"] == "DEGER" and esit(r["v"], o["v"]):
        return "gecti", None
    return "kaldi", {"beklenen": repr(o), "cevirici": repr(r)}


def motor_sinifi(t, n, motor):
    if t["gecersiz"] == "semantic":
        return "anlamsal_test"
    if n["ceviri"].get("E"):
        return "cql_to_elm_hatasi"
    try:
        e = normal_motor(n[motor].get("E"))
        if t["gecersiz"] == "true":
            return "gecti" if e == ("HATA",) else "kaldi"
        if n["ceviri"].get("O"):
            return "cikti_cevrilemedi"
        o = normal_motor(n[motor].get("O"))
    except Karsilastirilamaz:
        return "karsilastirilamadi"
    if e in (("HATA",), ("MOTOR_HATASI",)):
        return "kaldi"
    return "gecti" if esit(e, o) else "kaldi"


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--paket", required=True, help="cql-tests/tests/cql dizini")
    ap.add_argument("--is", type=int, default=4, dest="is_sayisi")
    ap.add_argument("--elm", default=None, help="ELM çalışma dizini (varsayılan: geçici)")
    ap.add_argument("--json", default=str(KOK / "testler" / "cql_tests_uyum.json"))
    ap.add_argument("--onbellek", default=None, help="motor sonuçlarının önbellek dosyası (varsa yeniden koşulmaz; --elm ile)")
    a = ap.parse_args()

    testler = testleri_oku(Path(a.paket))
    elm_dizini = Path(a.elm) if a.elm else Path(tempfile.mkdtemp(prefix="cqltests_elm_"))
    elm_dizini.mkdir(parents=True, exist_ok=True)
    print(f"{len(testler)} test okundu; motorlar koşuluyor...", file=sys.stderr, flush=True)
    if a.onbellek and Path(a.onbellek).exists():
        node = json.loads(Path(a.onbellek).read_text(encoding="utf-8"))
    else:
        node = node_kos(testler, elm_dizini, a.is_sayisi)
        if a.onbellek:
            Path(a.onbellek).write_text(json.dumps(node), encoding="utf-8")

    kayitlar = []
    for t in testler:
        n = node[t["id"]]
        sinif, ayrinti = cevirici_sinifi(t, n, elm_dizini)
        kayitlar.append({**t, "cevirici": sinif, "ayrinti": ayrinti,
                         "cqf": motor_sinifi(t, n, "cqf"), "cqljs": motor_sinifi(t, n, "cqljs"),
                         "ham": {"cqf": n["cqf"], "cqljs": n["cqljs"], "ceviri": n["ceviri"]}})
    Path(a.json).write_text(json.dumps({"kayitlar": kayitlar}, ensure_ascii=False, indent=1), encoding="utf-8")
    if not a.elm:
        shutil.rmtree(elm_dizini, ignore_errors=True)
    ozet(kayitlar)


def ozet(kayitlar):
    for hedef_ad, hedef in (("1.5.3", (1, 5, 3)), ("2.0", (2, 0))):
        ks = [k for k in kayitlar if uygulanir(k, hedef)]
        c = collections.Counter(k["cevirici"] for k in ks)
        alt = c["gecti"] + c["kaldi"] + c["istisna"]
        print(f"\n### Hedef sürüm {hedef_ad}: {len(ks)} test")
        print("| Sınıf | Sayı |\n|---|---:|")
        for s, n in sorted(c.items(), key=lambda x: -x[1]):
            print(f"| {s} | {n} |")
        if alt:
            print(f"\nAlt kümede {alt} test; çevirici uyumu {c['gecti']}/{alt} = %{100 * c['gecti'] / alt:.1f}")
            for m in ("cqf", "cqljs"):
                mc = collections.Counter(k[m] for k in ks if k["cevirici"] in ("gecti", "kaldi", "istisna"))
                print(f"  aynı testlerde {m}: {dict(mc)}")
        if hedef_ad == "1.5.3":
            print("\n| Dosya | Test | Alt kümede | Geçti | Kaldı | İstisna |\n|---|---:|---:|---:|---:|---:|")
            for dosya in sorted({k["dosya"] for k in ks}):
                d = [k for k in ks if k["dosya"] == dosya]
                dc = collections.Counter(k["cevirici"] for k in d)
                print(f"| {dosya} | {len(d)} | {dc['gecti'] + dc['kaldi'] + dc['istisna']} | {dc['gecti']} | "
                      f"{dc['kaldi']} | {dc['istisna']} |")
            for m in ("cqf", "cqljs"):
                mc = collections.Counter(k[m] for k in ks)
                print(f"\nTüm testlerde {m}: {dict(mc)}")


if __name__ == "__main__":
    main()
