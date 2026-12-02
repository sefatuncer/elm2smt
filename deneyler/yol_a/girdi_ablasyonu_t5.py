"""Girdi kaynağı ablasyonu ve yalnız motorlar arası karşılaştırmanın körlüğü, OpT5 (tarih işlemleri).

Sorular:
  S1  Ayrışmaları (D1, D2, D10–D13, B7) hangi girdi kaynağı tetikliyor: çözücü modelleri, elle seçilmiş sınır
      değerleri (ay sonu, 29 Şubat, hafta sınırı), saf rastgele girdi? Saf rastgele iki türlü: gerçekçi aralık
      (1900–2100, |n| <= 100) ve tam CQL aralığı (0001–9999, |n| <= 10.000). Null olasılığı 0,1.
  S2  Spesifikasyon modeli olmadan, iki motor soyu (cqf-js, cql-execution) birbiriyle karşılaştırılsaydı ayrışmanın
      örnekleri görünür müydü? Motorlar aynı yanlış değeri veriyorsa yalnız motor karşılaştırması kördür. Motorlar
      farklıysa fark görünür, ama hangisinin doğru olduğunu yalnız model söyler.

Atama: sınır ve çözücü vektörleri bir tanım için üretilir; yalnız o tanımın sonucunda o kaynağa yazılır. Rastgele
vektörler her tanımda sayılır. Eşit bütçe için tanım-vektör çifti sayısı raporlanır.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/girdi_ablasyonu_t5.py [--saf 2000] [--tohum 5]
"""
from __future__ import annotations

import argparse
import datetime as dt
import itertools
import json
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
import ceviri_dogrulama_t5 as t5  # noqa: E402
from ceviri_dogrulama import ARAC, CQL, esit, motor_surumu, motoru_calistir  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402
import z3  # noqa: E402

KAYNAKLAR = ["sinir", "cozucu", "aday_rastgele", "saf_gercekci", "saf_tam"]
SABIT = "sabit_test"  # serbest değişkeni olmayan tanım: girdiden bağımsız, spesifikasyondan yazılmış test
MOTORLAR = ["cqf-js", "cql-execution"]


def _gun(y, m, d):
    return t5.gun(dt.date(y, m, d))


ARALIK = {
    "gercekci": {"Date": (_gun(1900, 1, 1), _gun(2100, 12, 31)),
                 "DateTime": (t5.ms(dt.datetime(1900, 1, 1)), t5.ms(dt.datetime(2100, 12, 31, 23, 59, 59, 999000))),
                 "Integer": (-100, 100)},
    "tam": {"Date": (_gun(1, 1, 1), _gun(9999, 12, 31)),
            "DateTime": (t5.ms(dt.datetime(1, 1, 1)), t5.ms(dt.datetime(9999, 12, 31, 23, 59, 59, 999000))),
            "Integer": (-10_000, 10_000)},
}


def saf_vektor(rng, kip):
    v = {}
    for ad, tip in t5.tum_degiskenler().items():
        if tip == "Simdi":
            lo, hi = ARALIK[kip]["DateTime"]
            v[ad] = rng.randint(lo, hi)  # değerlendirme zamanı null olamaz
            continue
        if rng.random() < 0.1:
            v[ad] = None
            continue
        lo, hi = ARALIK[kip][tip]
        v[ad] = rng.randint(lo, hi)
    return v


def normal(mj):
    """Motor çıktısını motorlar arası karşılaştırma için normalleştirir."""
    if isinstance(mj, dict) and mj.get("t") == "HATA":
        return ("HATA",)
    x = t5.motor_degeri(mj)
    if isinstance(x, tuple) and x and x[0] == "?":
        return ("?", json.dumps(x[1], sort_keys=True))
    return x


def calis(tohum, n_saf, carpim, n_aday):
    rng = random.Random(tohum)
    elm = Path(tempfile.mkdtemp(prefix="elm_abl_"))
    try:
        subprocess.run(["node", str(ARAC), "cevir", "--dir", str(CQL), "--out", str(elm), t5.GIRDI, t5.KUTUPHANE],
                       check=True, capture_output=True, cwd=ARAC.parent)
        cv0 = Cevirici(elm, t5.KUTUPHANE, soyut=(t5.GIRDI,))
        terimler, ham = {}, []  # ham: (vektör, kaynak, hedef tanım ya da None)
        for ad in cv0.tanimlar():
            cv = Cevirici(elm, t5.KUTUPHANE, soyut=(t5.GIRDI,))
            try:
                d = cv.tanim(ad)
                hata = cv.hata_kosulu(ad)
            except AltKumeDisi:
                continue
            terimler[ad] = (d, cv.serbest, hata)
            listeler = [[(a, v) for v in t5.aday("Simdi" if a == t5.SIMDI else x.tip)] for a, x in cv.serbest.items()]
            secim = list(itertools.product(*listeler))
            if len(secim) > carpim:
                secim = rng.sample(secim, carpim)
            ham += [(t5.tamamla(dict(c), rng), "sinir", ad) for c in secim]
            ham += [(t5.tamamla(v, rng), "cozucu", ad) for v in t5.cozucu_vektorleri(cv, d, hata, rng)]
        ham += [(t5.tamamla({}, rng), "aday_rastgele", None) for _ in range(n_aday)]
        rng_saf = random.Random(tohum + 1000)
        ham += [(saf_vektor(rng_saf, "gercekci"), "saf_gercekci", None) for _ in range(n_saf)]
        ham += [(saf_vektor(rng_saf, "tam"), "saf_tam", None) for _ in range(n_saf)]

        dizin, essiz, etiket = {}, [], []
        sira = {k: 0 for k in KAYNAKLAR}  # rastgele kaynaklarda vektörün kendi kaynağındaki sırası (bütçe eğrisi için)
        for v, kaynak, hedef in ham:
            if v.get(t5.SIMDI) is None:
                v[t5.SIMDI] = rng.choice(t5.ADAY_SIMDI)
            k = tuple(sorted(v.items()))
            if k not in dizin:
                dizin[k] = len(essiz)
                essiz.append(v)
                etiket.append([])
            etiket[dizin[k]].append((kaynak, hedef, sira[kaynak]))
            sira[kaynak] += 1

        vakalar = [{"id": str(i), "kaynaklar": {t5.GIRDI: t5.stub(v)}, "simdi": v[t5.SIMDI]} for i, v in enumerate(essiz)]
        ifadeler = list(terimler)
        sonuc, sure = {}, {}
        for m in MOTORLAR:
            t0 = time.perf_counter()
            sonuc[m] = motoru_calistir(t5.KUTUPHANE, ifadeler, vakalar, motor=m, ortam={"TZ": "UTC"})
            sure[m] = round(time.perf_counter() - t0, 1)

        # tespit[motor][desen][kaynak] = örnek sayısı; ilk[motor][desen][kaynak] = en küçük kaynak sırası
        tespit = {m: {} for m in MOTORLAR}
        ilk = {m: {} for m in MOTORLAR}
        vektor_tespit = {m: {} for m in MOTORLAR}  # desen -> kaynak -> tetikleyen ayrı vektör sayısı
        sabit = {ad for ad, (_, serbest, _) in terimler.items() if not serbest}
        cift = {k: 0 for k in KAYNAKLAR + [SABIT]}  # kaynağa yazılan tanım-vektör çifti (bütçe)
        fark = {}  # desen -> {"motorlar_farkli": n, "motorlar_ayni": n}
        for i, v in enumerate(essiz):
            if any(sonuc[m][i]["hata"] for m in MOTORLAR):
                continue
            for ad in ifadeler:
                d, serbest, hata = terimler[ad]
                atama = {a: v.get(a) for a in serbest}
                z_hata = degerlendir(D("Boolean", z3.BoolVal(False), hata), atama, serbest)
                z = None if z_hata else degerlendir(d, atama, serbest)
                ilgili = [(k, s) for k, h, s in etiket[i] if h is None or h == ad]
                if ad in sabit:
                    ilgili = [(SABIT, 0)] if i == 0 else []
                for k, _ in ilgili:
                    cift[k] += 1
                desenler = {}
                for m in MOTORLAR:
                    mj = sonuc[m][i]["degerler"].get(ad)
                    m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
                    if z_hata or m_hata:
                        ok = z_hata == m_hata
                        mv = "HATA" if m_hata else t5.motor_degeri(mj)
                    else:
                        mv = t5.motor_degeri(mj)
                        ok = esit(z, mv)
                    if ok:
                        continue
                    desen = t5.siniflandir(ad, v, z, z_hata, mv, m_hata) or "aciklanamayan"
                    desenler[m] = desen
                    for k in {k for k, _ in ilgili}:
                        vt = vektor_tespit[m].setdefault(desen, {}).setdefault(k, set())
                        vt.add(i)
                    for k, s in ilgili:
                        tespit[m].setdefault(desen, {}).setdefault(k, 0)
                        tespit[m][desen][k] += 1
                        onceki = ilk[m].setdefault(desen, {}).get(k)
                        ilk[m][desen][k] = s if onceki is None else min(onceki, s)
                if desenler:
                    farkli = normal(sonuc["cqf-js"][i]["degerler"].get(ad)) != \
                        normal(sonuc["cql-execution"][i]["degerler"].get(ad))
                    for m, desen in desenler.items():
                        f = fark.setdefault(f"{m}:{desen}", {"motorlar_farkli": 0, "motorlar_ayni": 0})
                        f["motorlar_farkli" if farkli else "motorlar_ayni"] += 1
        uretilen = {k: sum(1 for _, kk, _ in ham if kk == k) for k in KAYNAKLAR}
        return {"kutuphane": t5.KUTUPHANE, "tohum": tohum, "motorlar": {m: motor_surumu(m) for m in MOTORLAR},
                "sure_s": sure, "vaka": len(essiz), "tanim": len(ifadeler), "uretilen_vektor": uretilen,
                "tanim_vektor_cifti": cift, "tespit": tespit, "sabit_tanimlar": sorted(sabit),
                "vektor_tespit": {m: {d: {k: len(x) for k, x in kk.items()} for d, kk in dd.items()}
                                  for m, dd in vektor_tespit.items()}, "ilk_sira": ilk, "motorlar_arasi": fark,
                "aralik": {k: {t: list(map(int, r)) for t, r in a.items()} for k, a in ARALIK.items()}}
    finally:
        shutil.rmtree(elm, ignore_errors=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--tohum", type=int, default=5)
    ap.add_argument("--saf", type=int, default=2000)
    ap.add_argument("--carpim", type=int, default=400)
    ap.add_argument("--aday", type=int, default=200)
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "girdi_ablasyonu_t5.json"))
    a = ap.parse_args()
    r = calis(a.tohum, a.saf, a.carpim, a.aday)
    Path(a.json).write_text(json.dumps(r, indent=1, ensure_ascii=False), encoding="utf-8")
    print(f"vaka {r['vaka']} | tanım {r['tanim']} | süre {r['sure_s']} | üretilen {r['uretilen_vektor']}")
    print(f"tanım-vektör çifti: {r['tanim_vektor_cifti']}")
    for m in MOTORLAR:
        for desen, k in sorted(r["tespit"][m].items()):
            print(f"  {m:14s} {desen:24s} " + "  ".join(f"{x}={k.get(x, 0)}" for x in KAYNAKLAR + [SABIT])
                  + f"  | ilk sıra {r['ilk_sira'][m][desen]}")
    for k, f in sorted(r["motorlar_arasi"].items()):
        print(f"  motorlar arası {k:40s} {f}")


if __name__ == "__main__":
    main()
