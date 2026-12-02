"""Spesifikasyon kahini mi, çoğunluk oyu mu? Üç bağımsız motor soyunda (cqf-js, cql-execution,
google-cql) aynı girdi vektörleri.

Soru: Biçimsel bir spesifikasyon modeli olmadan, yalnız motorları birbiriyle karşılaştırmak (diferansiyel test) ve
çoğunluk oyuyla doğruyu seçmek ayrışmaları doğru motora yükler mi?

Her (tanım, vektör) çifti için:
  s   = Z3 modelinin değeri (çalışma zamanı hatası dahil; kahin),
  e_m = her motorun değeri ("unsupported expression" ya da ayrıştırma hatası: motor bu çifti desteklemiyor, dışarıda).
En az bir motorun s'den saptığı çiftler şöyle sınıflanır:
  cogunluk_dogru  motorlar ayrışıyor, iki ya da üç motorun ortak değeri s'ye eşit (oy doğru motoru seçer),
  cogunluk_yanlis motorlar ayrışıyor, iki motorun ortak değeri s'den farklı (oy yanlış motoru doğru sayar),
  cogunluk_yok    üç motor üç ayrı değer verdi ya da yalnız iki motor destekliyor ve ayrışıyor,
  ortak_hata      destekleyen motorlar (en az iki) aynı değeri veriyor ve s'den farklı (diferansiyel test kör),
  karsilastirilamaz  yalnız bir motor destekliyor ve s'den sapıyor (diferansiyel test yapılamaz).
Çoğunluk yanlış ve ortak hata çiftleri için ayrıca "imza" sayılır: tanım, sınıf, aynı yanlış değeri veren motorlar,
kâhin değerinin türü (HATA / null / değer), o motorların değerinin türü ve girdilerde null olup olmadığı. İmza, aynı
tanımdaki farklı desenleri (ör. OpT1'de geçersiz aralık D2 ile açık null sınır D4+G2) ayırır; desen adı imzadan elle
verilir (SONUCLAR §10).
OpT4'te yorumlanmamış fonksiyon içeren tanımlarda kâhinin değeri her çiftte somut değildir; bu çiftler
"kahin_somut_degil" olarak ayrı sayılır ve sınıflanmaz.

Kütüphaneler: OpT1 (zaman ve aralık; vektörler ceviri_dogrulama ile aynı yoldan), OpT4 (dize işlemleri; vektörler
ceviri_dogrulama_t4 ile aynı yoldan), OpT5 (tarih işlemleri; vektörler ceviri_dogrulama_t5 ile aynı yoldan). Rastgele
vektör sayıları küçültülmüştür (süre); sınır ve çözücü vektörleri tam.

Dördüncü soy (isteğe bağlı): --blaze URL verilirse Blaze (Clojure) de koşulur (smt/blaze/blaze_motor.py; `$cql`,
girdi literal olarak gömülür). Dört motorda çoğunluk: en büyük eşit-değer grubu en az iki motorlu ve öteki her gruptan
büyükse vardır, ve en az üç motor çifti desteklemelidir; üç motorda kural öncekiyle aynıdır.

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/uc_motor_kahin.py [--kutuphane OpT1 OpT4 OpT5] [--tohum 7] [--json DOSYA]
      [--blaze http://localhost:8081/fhir]
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
import ceviri_dogrulama as t01  # noqa: E402
import ceviri_dogrulama_t4 as t4  # noqa: E402
import ceviri_dogrulama_t5 as t5  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402
import z3  # noqa: E402

sys.path.insert(0, str(SMT / "blaze"))
import blaze_motor  # noqa: E402

MOTORLAR = ["cqf-js", "cql-execution", "google-cql"]
BLAZE_URL = None  # --blaze ile verilir; verilirse MOTORLAR'a "blaze" eklenir
TEKIL_SINIFLA = None  # Blaze sapmalarının desen sınıflayıcısı: f(ad, atama, kahin, motor) -> desen | None (blaze_desen.py)
SOMUT_DEGIL = object()
DESTEKSIZ = object()
GIRDI = {"OpT1": "Girdi", "OpT0b": "Girdi", "OpT4": t4.GIRDI, "OpT5": t5.GIRDI}


def kahin_genel(terimler):
    def f(ad, v):
        d, serbest, hata = terimler[ad]
        atama = {a: v.get(a) for a in serbest}
        z_hata = degerlendir(D("Boolean", z3.BoolVal(False), hata), atama, serbest)
        return atama, (("HATA",) if z_hata else degerlendir(d, atama, serbest))
    return f


def kahin_t4(terimler):
    """Dize işlemlerinde çalışma zamanı hatası koşulu yok; UF içeren tanımlarda değer somut olmayabilir."""
    def f(ad, v):
        d, serbest, _ = terimler[ad]
        atama = {a: v.get(a) for a in serbest}
        alt = t4.ikame(atama, serbest)
        nul, val = t4._somut(d.nul, alt), t4._somut(d.v, alt)
        if not (t4.somut(nul) and (z3.is_true(nul) or t4.somut(val))):
            return atama, SOMUT_DEGIL
        return atama, (None if z3.is_true(nul) else t4.python_degeri(d.tip, val))
    return f


def desteksiz(mj):
    if not isinstance(mj, dict):
        return False
    return mj.get("t") == "DERLEME" or (mj.get("t") == "HATA" and "unsupported expression" in str(mj.get("v")))


def esit_deger(a, b):
    if isinstance(a, tuple) or isinstance(b, tuple):
        return a == b
    return t01.esit(a, b)


def vektorler_t1(elm, rng, n_rastgele, kut="OpT1"):
    """ceviri_dogrulama yolu (Girdi stub'ı): OpT1 ve OpT0b (Decimal temsili)."""
    degiskenler = t01.tum_degiskenler(kut)
    terimler, ham = {}, []
    elmj = json.loads((elm / f"{kut}.json").read_text(encoding="utf-8"))["library"]
    for s in elmj["statements"]["def"]:
        ad = s["name"]
        if s.get("type") == "FunctionDef":
            continue
        cv = Cevirici(elm, kut, uyum="spec")
        try:
            d = cv.tanim(ad)
        except AltKumeDisi:
            continue
        hata = cv.hata_kosulu(ad)
        terimler[ad] = (d, cv.serbest, hata)
        sabitler = t01.literaller(s["expression"], set())
        listeler = [[(a, v) for v in t01.adaylar(x.tip, sabitler, rng)] for a, x in cv.serbest.items()]
        carpim = list(itertools.product(*listeler))
        if len(carpim) > 400:
            carpim = rng.sample(carpim, 400)
        ham += [t01.rastgele_tamamla(dict(c), degiskenler, rng) for c in carpim]
        ham += [t01.rastgele_tamamla(v, degiskenler, rng) for v in t01.cozucu_vektorleri(d, cv.serbest, rng=rng, hata=hata)]
    ham += [t01.rastgele_tamamla({}, degiskenler, rng) for _ in range(n_rastgele)]
    gorulen, essiz = set(), []
    for v in ham:
        k = tuple(sorted((a, str(x)) for a, x in v.items()))
        if k not in gorulen:
            gorulen.add(k)
            essiz.append(v)
    vakalar = []
    for i, v in enumerate(essiz):
        kaynak = {"Girdi": t01.stub_girdi(v)}
        pm = t01.cql_metni_param(kut, v)
        if pm:
            kaynak[kut] = pm
        vakalar.append({"id": str(i), "kaynaklar": kaynak})
    return kut, terimler, essiz, vakalar, t01.motor_degeri, kahin_genel(terimler)


def vektorler_t4(elm, rng, n_rastgele, carpim_siniri=500):
    degiskenler = {f"{t4.GIRDI}.{a}": t for a, t in t4.ARAYUZ.items()}
    terimler, vektorler = {}, []
    elmj = json.loads((elm / f"{t4.KUTUPHANE}.json").read_text(encoding="utf-8"))["library"]
    for s in elmj["statements"]["def"]:
        ad = s["name"]
        cv = Cevirici(elm, t4.KUTUPHANE, soyut=(t4.GIRDI,))
        try:
            d = cv.tanim(ad)
        except AltKumeDisi:
            continue
        terimler[ad] = (d, cv.serbest, None)
        listeler = [[(a, v) for v in t4.ADAYLAR[x.tip]] for a, x in cv.serbest.items()]
        carpim = list(itertools.product(*listeler))
        if len(carpim) > carpim_siniri:
            carpim = rng.sample(carpim, carpim_siniri)
        vektorler.extend(dict(c) for c in carpim)
        vektorler.extend(t4.cozucu_vektorleri(d, cv.serbest, rng))
    vektorler += [{} for _ in range(n_rastgele)]
    gorulen, essiz = set(), []
    for v in vektorler:
        tam = {a: v.get(a, rng.choice(t4.ADAYLAR[t])) for a, t in degiskenler.items()}
        k = tuple(sorted((a, repr(x)) for a, x in tam.items()))
        if k not in gorulen:
            gorulen.add(k)
            essiz.append(tam)
    vakalar = [{"id": str(i), "kaynaklar": {t4.GIRDI: t4.stub(v)}} for i, v in enumerate(essiz)]
    return t4.KUTUPHANE, terimler, essiz, vakalar, t01.motor_degeri, kahin_t4(terimler)


def vektorler_t5(elm, rng, n_rastgele):
    terimler, ham = {}, []
    cv0 = Cevirici(elm, t5.KUTUPHANE, soyut=(t5.GIRDI,))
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
        if len(secim) > 400:
            secim = rng.sample(secim, 400)
        ham += [t5.tamamla(dict(c), rng) for c in secim]
        ham += [t5.tamamla(v, rng) for v in t5.cozucu_vektorleri(cv, d, hata, rng)]
    ham += [t5.tamamla({}, rng) for _ in range(n_rastgele)]
    gorulen, essiz = set(), []
    for v in ham:
        if v.get(t5.SIMDI) is None:
            v[t5.SIMDI] = rng.choice(t5.ADAY_SIMDI)
        k = tuple(sorted(v.items()))
        if k not in gorulen:
            gorulen.add(k)
            essiz.append(v)
    vakalar = [{"id": str(i), "kaynaklar": {t5.GIRDI: t5.stub(v)}, "simdi": v[t5.SIMDI]} for i, v in enumerate(essiz)]
    return t5.KUTUPHANE, terimler, essiz, vakalar, t5.motor_degeri, kahin_genel(terimler)


def tur(x):
    """İmza için değer türü: HATA, null ya da değer."""
    if x is None:
        return "null"
    if isinstance(x, tuple) and x[:1] == ("HATA",):
        return "HATA"
    return "deger"


def calis(kutuphane, tohum, n_rastgele):
    rng = random.Random(tohum)
    elm = Path(tempfile.mkdtemp(prefix="elm_uc_"))
    try:
        subprocess.run(["node", str(t01.ARAC), "cevir", "--dir", str(t01.CQL), "--out", str(elm), GIRDI[kutuphane],
                        kutuphane], check=True, capture_output=True, cwd=t01.ARAC.parent)
        uret = {"OpT1": vektorler_t1, "OpT0b": lambda e, r, n: vektorler_t1(e, r, n, kut="OpT0b"),
                "OpT4": vektorler_t4, "OpT5": vektorler_t5}[kutuphane]
        kut, terimler, essiz, vakalar, mdeger, kahin = uret(elm, rng, n_rastgele)
        ifadeler = list(terimler)
        sonuc, sure = {}, {}
        for m in MOTORLAR:
            t0 = time.perf_counter()
            if m == "blaze":
                sonuc[m] = blaze_motor.calistir(kut, ifadeler, vakalar, elm, t01.CQL, BLAZE_URL)
            else:
                sonuc[m] = t01.motoru_calistir(kut, ifadeler, vakalar, motor=m, ortam={"TZ": "UTC"})
            sure[m] = round(time.perf_counter() - t0, 1)
        # Motor değerleri bir kez çözülür; sınıflama motor kümesi başına yapılır (üç soy; Blaze varsa dört soy).
        kahin_deger, motor_deger = {}, {}
        for i, v in enumerate(essiz):
            for ad in ifadeler:
                kahin_deger[i, ad] = kahin(ad, v)
                for m in MOTORLAR:
                    mj = sonuc[m][i]["degerler"].get(ad)
                    if desteksiz(mj):
                        x = DESTEKSIZ
                    elif isinstance(mj, dict) and mj.get("t") == "HATA":
                        x = ("HATA",)
                    else:
                        x = mdeger(mj)
                        x = ("?", json.dumps(x[1], sort_keys=True)) if isinstance(x, tuple) and x and x[0] == "?" else x
                    motor_deger[m, i, ad] = x

        def cift_sinifi(i, ad, motorlar):
            """Bir (vaka, tanım) çiftinin sınıfı: (sınıf, değerler, yanılan motorlar, gruplar).
            Kâhin somut değer vermiyorsa ya da hiçbir motor sapmıyorsa sınıf None."""
            atama, s = kahin_deger[i, ad]
            if s is SOMUT_DEGIL:
                return None, {}, [], []
            deg = {m: motor_deger[m, i, ad] for m in motorlar if motor_deger[m, i, ad] is not DESTEKSIZ}
            yanlis = [m for m, x in deg.items() if not esit_deger(s, x)]
            if not yanlis:
                return None, deg, yanlis, []
            gruplar = []  # eşit değerli motor grupları
            for m, x in deg.items():
                for g in gruplar:
                    if esit_deger(deg[g[0]], x):
                        g.append(m)
                        break
                else:
                    gruplar.append([m])
            if len(deg) < 2:
                k = "karsilastirilamaz"
            elif len(gruplar) == 1:
                k = "ortak_hata"
            else:
                buyuk = max(gruplar, key=len)
                digerleri = [len(g) for g in gruplar if g is not buyuk]
                if len(buyuk) >= 2 and len(deg) >= 3 and all(len(buyuk) > x for x in digerleri):
                    k = "cogunluk_dogru" if esit_deger(s, deg[buyuk[0]]) else "cogunluk_yanlis"
                else:
                    k = "cogunluk_yok"
            return k, deg, yanlis, gruplar

        def gecis_say(uc, dort):
            """Aynı çiftin üç ve dört motordaki sınıfı: "tanım|sınıf3|sınıf4" -> çift (sapma yoksa "sapma_yok")."""
            g = Counter()
            for i, v in enumerate(essiz):
                if any(sonuc[m][i]["hata"] for m in dort):
                    continue
                for ad in ifadeler:
                    k3 = cift_sinifi(i, ad, uc)[0] or "sapma_yok"
                    k4 = cift_sinifi(i, ad, dort)[0] or "sapma_yok"
                    if (k3, k4) != ("sapma_yok", "sapma_yok"):
                        g[f"{ad}|{k3}|{k4}"] += 1
            return dict(sorted(g.items()))

        def sinifla(motorlar):
            sinif = Counter()
            tanim_sinif = {}
            yanlis_motor = Counter()  # (motor, sınıf) -> çift
            tanim_yanlis = Counter()  # (tanım, sınıf, yanılan motorlar) -> çift
            imza = Counter()  # çoğunluk yanlış / ortak hata: (tanım, sınıf, ortak yanlış grup, türler, null girdi) -> çift
            imza_ornek = {}
            ornek = {}
            cift = desteksiz_cift = somut_degil = 0
            for i, v in enumerate(essiz):
                if any(sonuc[m][i]["hata"] for m in motorlar):
                    continue
                for ad in ifadeler:
                    atama, s = kahin_deger[i, ad]
                    cift += 1
                    if s is SOMUT_DEGIL:
                        somut_degil += 1
                        continue
                    k, deg, yanlis, gruplar = cift_sinifi(i, ad, motorlar)
                    if len(deg) < len(motorlar):
                        desteksiz_cift += 1
                    if k is None:
                        continue
                    sinif[k] += 1
                    tanim_sinif.setdefault(ad, Counter())[k] += 1
                    for m in yanlis:
                        yanlis_motor[f"{m}|{k}"] += 1
                    tanim_yanlis[f"{ad}|{k}|{'+'.join(sorted(yanlis))}"] += 1
                    if k in ("cogunluk_yanlis", "ortak_hata"):
                        grup = gruplar[0] if k == "ortak_hata" else max(gruplar, key=len)
                        nul = "null_girdi" if any(atama[a] is None for a in atama) else "dolu_girdi"
                        ik = f"{ad}|{k}|{'+'.join(sorted(grup))}|kahin={tur(s)}|grup={tur(deg[grup[0]])}|{nul}"
                        imza[ik] += 1
                        if len(imza_ornek.setdefault(ik, [])) < 2:
                            imza_ornek[ik].append({"girdi": {a: str(atama[a]) for a in atama}, "spec": str(s),
                                                   **{m: str(x) for m, x in deg.items()}})
                    if len(ornek.setdefault(f"{ad}|{k}", [])) < 2:
                        ornek[f"{ad}|{k}"].append({"girdi": {a: str(atama[a]) for a in atama}, "spec": str(s),
                                                   **{m: str(x) for m, x in deg.items()}})
            return {"motor_kumesi": list(motorlar), "cift": cift, "en_az_bir_motor_desteklemiyor": desteksiz_cift,
                    "kahin_somut_degil": somut_degil, "sinif": dict(sinif), "yanlis_motor": dict(yanlis_motor),
                    "tanim_yanlis": dict(sorted(tanim_yanlis.items())),
                    "tanim_sinif": {a: dict(c) for a, c in sorted(tanim_sinif.items())}, "ornek": ornek,
                    "imza": dict(sorted(imza.items())), "imza_ornek": imza_ornek}

        def tekil(m):
            """Tek motorun kâhinden sapması (desen ataması için): tanım | kâhin türü | motor türü | null girdi."""
            c, ornek, destek, sapma = Counter(), {}, 0, 0
            desen, desen_tanim, desen_ornek = Counter(), {}, {}
            for i, v in enumerate(essiz):
                if sonuc[m][i]["hata"]:
                    continue
                for ad in ifadeler:
                    atama, s = kahin_deger[i, ad]
                    x = motor_deger[m, i, ad]
                    if s is SOMUT_DEGIL or x is DESTEKSIZ:
                        continue
                    destek += 1
                    if esit_deger(s, x):
                        continue
                    sapma += 1
                    if TEKIL_SINIFLA is not None:
                        dn = TEKIL_SINIFLA(ad, atama, s, x) or "aciklanamayan"
                        desen[dn] += 1
                        desen_tanim.setdefault(ad, Counter())[dn] += 1
                        if len(desen_ornek.setdefault(f"{ad}|{dn}", [])) < 2:
                            desen_ornek[f"{ad}|{dn}"].append({"girdi": {a: str(atama[a]) for a in atama}, "spec": str(s),
                                                              m: str(x)})
                    nul = "null_girdi" if any(atama[a] is None for a in atama) else "dolu_girdi"
                    k = f"{ad}|kahin={tur(s)}|motor={tur(x)}|{nul}"
                    c[k] += 1
                    if len(ornek.setdefault(k, [])) < 2:
                        ornek[k].append({"girdi": {a: str(atama[a]) for a in atama}, "spec": str(s), m: str(x)})
            return {"desteklenen_cift": destek, "sapma": sapma, "imza": dict(sorted(c.items())), "imza_ornek": ornek,
                    **({"desen": dict(desen), "desen_tanim": {a: dict(v) for a, v in sorted(desen_tanim.items())},
                        "desen_ornek": desen_ornek} if TEKIL_SINIFLA is not None else {})}

        uc = [m for m in MOTORLAR if m != "blaze"]
        r = sinifla(uc)
        ek = {}
        if "blaze" in MOTORLAR:
            ek = {"dort_motor": sinifla(MOTORLAR), "dort_motor_gecis": gecis_say(uc, MOTORLAR), "blaze_tekil": tekil("blaze"),
                  "blaze_tanilama": dict(blaze_motor.DIAG.most_common())}
        return {"kutuphane": kut, "tohum": tohum,
                "motorlar": {m: (blaze_motor.surum(BLAZE_URL) if m == "blaze" else t01.motor_surumu(m)) for m in MOTORLAR},
                "sure_s": sure, "vaka": len(essiz), "tanim": len(ifadeler),
                **{k: v for k, v in r.items() if k != "motor_kumesi"}, **ek}
    finally:
        shutil.rmtree(elm, ignore_errors=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--kutuphane", nargs="+", default=["OpT1", "OpT4", "OpT5"], choices=["OpT0b", "OpT1", "OpT4", "OpT5"])
    ap.add_argument("--tohum", type=int, default=7)
    ap.add_argument("--rastgele", type=int, default=300)
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "uc_motor_kahin.json"))
    ap.add_argument("--blaze", default=None, help="Blaze FHIR tabanı (ör. http://localhost:8081/fhir)")
    a = ap.parse_args()
    global BLAZE_URL
    if a.blaze:
        BLAZE_URL = a.blaze
        MOTORLAR.append("blaze")
    tum = []
    for k in a.kutuphane:
        r = calis(k, a.tohum, a.rastgele)
        tum.append(r)
        print(f"== {k}: vaka {r['vaka']}, tanım {r['tanim']}, çift {r['cift']}, süre {r['sure_s']}, "
              f"bir motorca desteklenmeyen çift {r['en_az_bir_motor_desteklemiyor']}, kâhin somut değil {r['kahin_somut_degil']}")
        print(f"   sınıf: {r['sinif']}")
        print(f"   yanlış motor: {r['yanlis_motor']}")
        if r.get("dort_motor"):
            d4 = r["dort_motor"]
            print(f"   dört motor (Blaze dahil): sınıf {d4['sinif']}; desteksiz çift {d4['en_az_bir_motor_desteklemiyor']}")
            bt = r["blaze_tekil"]
            print(f"   Blaze tek başına: desteklenen çift {bt['desteklenen_cift']}, kâhinden sapma {bt['sapma']}")
            print(f"   blaze tanılama: {r['blaze_tanilama']}")
        for ad, c in r["tanim_sinif"].items():
            print(f"   {ad:22s} {c}", flush=True)
        # ensure_ascii=True: dize vektörlerinde eşi olmayan UTF-16 yarımları var; UTF-8 bunları yazamaz.
        Path(a.json).write_text(json.dumps(tum, indent=1, ensure_ascii=True), encoding="utf-8")  # her kütüphaneden sonra


if __name__ == "__main__":
    main()
