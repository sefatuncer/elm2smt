"""Anlamsal kapsam: ELM->Z3 çeviricisini derlem kütüphanelerinin her ifade tanımında koşturur.

Sözdizimsel sayım (elm_dugum_sayimi.py) bir tanımın düğüm türlerinin alt kümede olup olmadığına bakar. Bu betik
çeviricinin tanımı gerçekten kabul edip etmediğini ölçer. Sınıflar:
- tam: tanım çevrildi; kendi içinde soyutlama yok (başvurduğu veri tanımları soyutlanmış olabilir);
- veri-soyut: tanım Retrieve içeriyor ve tasarım gereği serbest değişkenle soyutlandı;
- sorgu-soyut: tanımdaki sorgu çevrilemedi ve tanım soyutlandı (aşırı yaklaşıklama);
- disi: çevirici AltKumeDisi fırlattı (neden kaydedilir);
- hata: beklenmeyen istisna (çeviricide düzeltilecek kusur).

Karar mantığı tanımları (Retrieve ve Query içermeyen) ile veri erişimi tanımları ayrı raporlanır; bu ayrım
elm_dugum_sayimi.py ile aynıdır. Fonksiyon tanımları ayrıca denenmez; çağrıldıkları yerde açılır.

ELM kaynağı (--elm):
- derlenen (varsayılan): paketteki CQL kaynakları (text/cql) bu deponun hattıyla (cql2elm/cql_arac.mjs,
  EnableResultTypes) yeniden derlenir. Veri tanımlarının soyutlanması sonuç tipine dayanır; yayımlanan ELM'lerde
  sonuç tipi çoğunlukla yoktur. Derleme hatası veren kütüphaneler ölçüme girmez, ayrıca sayılır.
- yayimlanan: paketteki ELM (application/elm+json) olduğu gibi kullanılır.

Kullanım (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 derlem/anlamsal_kapsam.py --corpus AD=yol1[,yol2] [--corpus ...]
      [--degerkumesi hata|uf] [--json cikti.json]
"""
from __future__ import annotations

import argparse
import base64
import collections
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

KOK = Path(__file__).resolve().parent
sys.path.insert(0, str(KOK))
sys.path.insert(0, str(KOK.parent / "cevirici"))
from elm_dugum_sayimi import HARIC_KUTUPHANE, gez, library_kaynaklari  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici  # noqa: E402

YARDIMCI = {"FHIRHelpers"}  # çevirici bu kütüphanenin tek argümanlı çağrılarını özdeşlik sayar


def _neden_normal(mesaj: str) -> str:
    """Nedeni gruplanabilir hale getirir: tanıma özgü adlar, URL'ler ve sayılar atılır."""
    m = re.sub(r"https?://\S+", "<url>", mesaj)
    m = re.sub(r"'[^']*'|\"[^\"]*\"", "<ad>", m)
    m = re.sub(r"\(konum [^)]*\)", "", m)
    m = re.sub(r"serbest değişken tipi (desteklenmiyor|bilinmiyor): [^:]+", r"serbest değişken tipi \1", m)
    m = re.sub(r"takma ad bulunamadı: .*", "takma ad bulunamadı", m)
    m = re.sub(r"include bulunamadı: .*", "include bulunamadı", m)
    m = re.sub(r"\d+", "N", m)
    return m.strip()[:120]


ARAC = KOK.parent / "cql2elm" / "cql_arac.mjs"
_KUTUPHANE_SATIRI = re.compile(r"^[ \t]*library[ \t]+\"?([A-Za-z_][A-Za-z0-9_]*)", re.M)


def cql_kaynaklari(yol):
    """.tgz ya da klasördeki Library kaynaklarından (kütüphane adı, CQL metni) üretir."""
    def coz(ham):
        try:
            r = json.loads(ham)
        except Exception:  # noqa: BLE001
            return None
        if not isinstance(r, dict) or r.get("resourceType") != "Library":
            return None
        for c in r.get("content", []) or []:
            if c.get("contentType") == "text/cql" and c.get("data"):
                metin = base64.b64decode(c["data"]).decode("utf-8")
                m = _KUTUPHANE_SATIRI.search(metin)
                if m:
                    return m.group(1), metin
        return None

    if os.path.isfile(yol) and yol.endswith((".tgz", ".tar.gz")):
        with tarfile.open(yol, "r:gz") as t:
            for m in t.getmembers():
                ad = os.path.basename(m.name)
                if m.isfile() and ad.startswith("Library-") and ad.endswith(".json"):
                    f = t.extractfile(m)
                    sonuc = coz(f.read()) if f else None
                    if sonuc:
                        yield sonuc
    elif os.path.isdir(yol):
        for p in sorted(glob.glob(os.path.join(yol, "*.json"))):
            with open(p, "rb") as f:
                sonuc = coz(f.read())
            if sonuc:
                yield sonuc


def derlem_derle(yollar, dizin: Path, bagimliliklar=()):
    """CQL kaynaklarını dizin/cql altına yazar, hepsini dizine ELM olarak derler. (elm sözlüğü, derlenemeyenler).
    bagimliliklar: derlemde olmayan include'ların (ör. FHIRHelpers) alınacağı paketler; ölçüme girmezler."""
    cql = dizin / "cql"
    cql.mkdir()
    adlar = []
    for yol in yollar:
        for ad, metin in cql_kaynaklari(yol):
            (cql / f"{ad}.cql").write_text(metin, encoding="utf-8")
            if ad not in adlar:
                adlar.append(ad)
    for yol in bagimliliklar:
        for ad, metin in cql_kaynaklari(yol):
            if not (cql / f"{ad}.cql").exists():
                (cql / f"{ad}.cql").write_text(metin, encoding="utf-8")
    p = subprocess.run(["node", str(ARAC), "cevir", "--dir", str(cql), "--out", str(dizin), *adlar],
                       capture_output=True, text=True, encoding="utf-8", cwd=ARAC.parent)
    derlenemeyen = {}
    for satir in p.stderr.splitlines():
        m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*): (\d+) hata$", satir)
        if m:
            derlenemeyen[m.group(1)] = int(m.group(2))
    elm = {}
    for ad in adlar:
        f = dizin / f"{ad}.json"
        if f.exists() and ad not in derlenemeyen:
            elm[ad] = json.loads(f.read_text(encoding="utf-8"))
    return elm, derlenemeyen


def derlem_yukle(yollar):
    json_elm, xml_elm = {}, set()
    for yol in yollar:
        for ad, elm in library_kaynaklari(yol):
            lib = elm.get("library", {})
            ident = (lib.get("identifier", {}) or {}).get("id") or ad
            if "annotation" not in lib and "includes" not in lib and "usings" not in lib and \
                    "valueSets" not in lib and "parameters" not in lib and set(lib) <= {"identifier", "statements"}:
                xml_elm.add(ident)  # elm_xml_coz çıktısı: yalnız tanımlar, tip bilgisi yok
            json_elm[ident] = elm
    return json_elm, xml_elm


def kapsam(ad, yollar, degerkumesi, elm_kaynagi="derlenen", bagimliliklar=()):
    dizin = Path(tempfile.mkdtemp(prefix="anlamsal_"))
    derlenemeyen = {}
    try:
        if elm_kaynagi == "derlenen":
            kutuphaneler, derlenemeyen = derlem_derle(yollar, dizin, bagimliliklar)
            xml_elm = set()
        else:
            kutuphaneler, xml_elm = derlem_yukle(yollar)
            for ident, elm in kutuphaneler.items():
                (dizin / f"{ident}.json").write_text(json.dumps(elm), encoding="utf-8")
        kayitlar = []
        for ident, elm in sorted(kutuphaneler.items()):
            if ident in HARIC_KUTUPHANE or ident in xml_elm:
                continue
            defs = (elm.get("library", {}).get("statements", {}) or {}).get("def", []) or []
            cv = Cevirici(dizin, ident, soyut=(), bilinmeyen_degerkumesi=degerkumesi)
            for d in defs:
                if d.get("type") == "FunctionDef" or (d.get("name") == "Patient" and d.get("context") == "Patient"):
                    continue
                turler = []
                gez(d.get("expression"), turler)
                if not turler:
                    continue
                tur = "veri" if {"Retrieve", "Query"} & set(turler) else "karar"
                t0 = time.perf_counter()
                try:
                    cv.tanim(d["name"])
                    kendi = [u for u in cv.uyarilar if u.startswith(f"{ident}.{d['name']}: ")]
                    if not kendi:
                        sinif, neden = "tam", ""
                    elif "veri erişimi (Retrieve)" in kendi[0]:
                        sinif, neden = "veri-soyut", ""
                    else:
                        sinif, neden = "sorgu-soyut", _neden_normal(kendi[0].split("sorgu çevrilemedi (", 1)[-1])
                except AltKumeDisi as e:
                    sinif, neden = "disi", _neden_normal(str(e))
                except RecursionError:
                    sinif, neden = "hata", "RecursionError"
                except Exception as e:  # noqa: BLE001 — kusurlar sayılır ve raporlanır
                    sinif, neden = "hata", f"{type(e).__name__}: {_neden_normal(str(e))}"
                kayitlar.append({"kutuphane": ident, "ad": d["name"], "tur": tur, "sinif": sinif, "neden": neden,
                                 "sure": round(time.perf_counter() - t0, 3)})
        return {"derlem": ad, "elm": elm_kaynagi, "kutuphane": len(kutuphaneler) - len(xml_elm & set(kutuphaneler)),
                "xml_elm_atlanan": sorted(xml_elm), "derlenemeyen": derlenemeyen, "kayitlar": kayitlar}
    finally:
        shutil.rmtree(dizin, ignore_errors=True)


def ozet(r):
    k = r["kayitlar"]
    sat = [f"### {r['derlem']} (ELM: {r['elm']})", f"- Kütüphane: {r['kutuphane']}; XML ELM nedeniyle atlanan: "
           f"{len(r['xml_elm_atlanan'])}; derlenemeyen: {len(r['derlenemeyen'])} "
           f"{sorted(r['derlenemeyen'])[:6]}"]
    for tur in ("karar", "veri"):
        alt = [x for x in k if x["tur"] == tur]
        say = collections.Counter(x["sinif"] for x in alt)
        n = len(alt) or 1
        sat.append(f"- {tur} tanımı {len(alt)}: " + ", ".join(
            f"{s} {say[s]} (%{100 * say[s] / n:.1f})" for s in ("tam", "veri-soyut", "sorgu-soyut", "disi", "hata")
            if say[s]))
    for sinif in ("disi", "sorgu-soyut", "hata"):
        nedenler = collections.Counter(x["neden"] for x in k if x["sinif"] == sinif and x["tur"] == "karar")
        if nedenler:
            sat.append(f"- karar mantığında {sinif} nedenleri: " + "; ".join(f"{m} ({c})" for m, c in nedenler.most_common(8)))
    yavas = sorted(k, key=lambda x: -x["sure"])[:3]
    sat.append("- en yavaş tanımlar (s): " + ", ".join(f"{x['sure']}" for x in yavas))
    return "\n".join(sat)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    sys.setrecursionlimit(20000)
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", action="append", required=True, help="AD=yol1[,yol2]")
    ap.add_argument("--degerkumesi", choices=["hata", "uf"], default="hata",
                    help="genişletmesi verilmemiş değer kümesi: AltKumeDisi ya da yorumlanmamış üyelik")
    ap.add_argument("--elm", choices=["derlenen", "yayimlanan"], default="derlenen")
    ap.add_argument("--bagimlilik", action="append", default=[],
                    help="eksik include'ların alınacağı paket (.tgz ya da klasör); ölçüme girmez")
    ap.add_argument("--json")
    a = ap.parse_args()
    sonuclar = []
    for c in a.corpus:
        ad, yollar = c.split("=", 1)
        r = kapsam(ad, yollar.split(","), a.degerkumesi, a.elm, a.bagimlilik)
        sonuclar.append(r)
        print(ozet(r), flush=True)
    if a.json:
        Path(a.json).write_text(json.dumps(sonuclar, ensure_ascii=False, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
