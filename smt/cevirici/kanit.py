"""Doğrulama kipleri için arayüz: K1 özellik kanıtı, K2 eşdeğerlik, ilişkisel özellikler.

Özellikler CQL'de yazılabilir: bir özellik kütüphanesi karar kütüphanesini include eder ve Boolean
tanımlar içerir. `kanitla` bir tanımın bütün girdilerde `true` olduğunu (null ve false ihlaldir)
ve değerlendirmenin çalışma zamanı hatasıyla bitmediğini kanıtlar ya da karşı örnek döndürür.

Karşı örnekler stub Girdi kütüphanesine çevrilebilir (motorda yeniden oynatma için).
"""

from __future__ import annotations

import datetime as _dt
from dataclasses import dataclass, field
from fractions import Fraction

import z3

from elm2smt import Cevirici, D, _null_benzeri, _sec, dize_py, dogru_mu


@dataclass
class Sonuc:
    kanitlandi: bool
    karsi_ornek: dict | None = None
    neden: str | None = None  # "yanlış", "null", "hata"
    sure_ms: float | None = None
    istatistik: dict = field(default_factory=dict)


# ---- ortam varsayımları ----
# Klinik zaman damgaları için veri alanı varsayımı (Cevirici(..., zaman_araligi=KLINIK_ZAMAN)). Bu olmadan özellikler
# CQL aralığının ucunda (ör. 9999-12-31 + 24 saat) tarih aritmetiğinin aralık dışı hatasıyla karşı örnek verir;
# bu karşı örnekler gerçektir ama klinik olarak anlamsızdır.
KLINIK_ZAMAN = (_dt.date(1900, 1, 1), _dt.date(2199, 12, 31))


def aralik(cv: Cevirici, ad: str, alt=None, ust=None, null_olabilir=True):
    x = cv.serbest_degisken_ad(ad)
    k = []
    if alt is not None:
        k.append(z3.Implies(z3.Not(x.nul), x.v >= alt))
    if ust is not None:
        k.append(z3.Implies(z3.Not(x.nul), x.v <= ust))
    if not null_olabilir:
        k.append(z3.Not(x.nul))
    return z3.And(k) if k else z3.BoolVal(True)


def null_degil(cv: Cevirici, ad: str):
    return z3.Not(cv.serbest_degisken_ad(ad).nul)


# ---- model -> atama ----
def atamaya(m: z3.ModelRef, serbest: dict[str, D]) -> dict:
    out = {}
    for ad, x in serbest.items():
        if z3.is_true(m.eval(x.nul, model_completion=True)):
            out[ad] = None
            continue
        v = m.eval(x.v, model_completion=True)
        if x.tip == "Boolean":
            out[ad] = z3.is_true(v)
        elif x.tip in ("Integer", "DateTime"):
            out[ad] = v.as_long()
        elif x.tip == "Decimal":
            out[ad] = Fraction(v.numerator_as_long(), v.denominator_as_long())
        elif x.tip == "String":
            out[ad] = dize_py(v)
    return out


def _coz(hedef, varsayimlar, serbest, zaman_asimi_ms):
    s = z3.Solver()
    if zaman_asimi_ms:
        s.set("timeout", zaman_asimi_ms)
    s.add(*varsayimlar)
    s.add(hedef)
    r = s.check()
    ist = {k: s.statistics().get_key_value(k) for k in s.statistics().keys() if k in ("time", "memory", "conflicts")}
    if r == z3.unsat:
        return None, ist
    if r == z3.unknown:
        raise RuntimeError(f"çözücü karar veremedi: {s.reason_unknown()}")
    return atamaya(s.model(), serbest), ist


def _sirala(ls: D):
    """Sembolik listenin i. mevcut elemanı: [(var_mı, eleman)] (konumdan bağımsız karşılaştırma için)."""
    n = len(ls.v)
    sira = [z3.Sum([z3.If(m, 1, 0) for m, _ in ls.v[:j]]) if j else z3.IntVal(0) for j in range(n)]
    out = []
    for i in range(n):
        kos = [(z3.And(m, sira[j] == i), e) for j, (m, e) in enumerate(ls.v)]
        el = _null_benzeri(ls.v[0][1])
        for k, e in reversed(kos):
            el = _sec(k, e, el)
        out.append((z3.Or([k for k, _ in kos]), el))
    return out


def fark(a: D, b: D):
    """İki sembolik değer farklı mı (Bool terim): null bayrağı dahil, yapısal tiplerde alan alan.
    Listeler mevcut elemanların sırasıyla karşılaştırılır; aralıklar aynı kapalılıkta olmalıdır."""
    if a.tip != b.tip and "Any" not in (a.tip, b.tip):
        raise TypeError(f"tipler farklı: {a.tip} / {b.tip}")
    if "Any" in (a.tip, b.tip):
        return a.nul != b.nul
    if a.tip == "Interval":
        (alo, ahi, alc, ahc), (blo, bhi, blc, bhc) = a.v, b.v
        if (alc, ahc) != (blc, bhc):
            raise TypeError("farklı kapalılıkta aralıklar (normalleştirilmedi)")
        ic = z3.Or(fark(alo, blo), fark(ahi, bhi))
    elif a.tip == "Tuple":
        if set(a.v) != set(b.v):
            raise TypeError("farklı demet yapıları")
        ic = z3.Or([fark(a.v[k], b.v[k]) for k in a.v]) if a.v else z3.BoolVal(False)
    elif a.tip == "Code":
        ic = z3.Or(a.v[0] != b.v[0], a.v[1] != b.v[1])
    elif a.tip == "List":
        sa, sb = _sirala(a), _sirala(b)
        while len(sa) < len(sb):
            sa.append((z3.BoolVal(False), _null_benzeri(sb[len(sa)][1])))
        while len(sb) < len(sa):
            sb.append((z3.BoolVal(False), _null_benzeri(sa[len(sb)][1])))
        ic = (z3.Or([z3.Or(ma != mb, z3.And(ma, fark(ea, eb))) for (ma, ea), (mb, eb) in zip(sa, sb)])
              if sa else z3.BoolVal(False))
    elif a.tip in ("ValueSet", "CodeSystem"):
        raise TypeError(f"karşılaştırılamaz tip: {a.tip}")
    else:
        if a.tip == "Quantity" and a.birim != b.birim:
            raise TypeError(f"farklı birimler: {a.birim} / {b.birim}")
        ic = a.v != b.v
    return z3.Or(a.nul != b.nul, z3.And(z3.Not(a.nul), ic))


def kanitla(cv: Cevirici, ad: str, varsayimlar=(), kutuphane=None, zaman_asimi_ms=60_000) -> Sonuc:
    """K1: `ad` tanımı varsayımlar altında her girdide true mu (hatasız)?

    Çeviricinin ortam kısıtları (ör. liste uzunluğu 0..k) varsayımlara kendiliğinden eklenir."""
    d = cv.tanim(ad, kutuphane)
    if d.tip != "Boolean":
        raise TypeError(f"özellik Boolean olmalı: {ad}: {d.tip}")
    hata = cv.hata_kosulu(ad, kutuphane)
    ihlal = z3.Or(z3.Not(dogru_mu(d)), hata)
    import time

    t0 = time.perf_counter()
    ko, ist = _coz(ihlal, [*varsayimlar, *cv.kisitlar], cv.serbest, zaman_asimi_ms)
    sure = (time.perf_counter() - t0) * 1000
    if ko is None:
        return Sonuc(True, sure_ms=sure, istatistik=ist)
    from elm2smt import degerlendir

    if degerlendir(D("Boolean", z3.BoolVal(False), hata), ko, cv.serbest):
        neden = "hata"
    else:
        val = degerlendir(d, ko, cv.serbest)
        neden = "null" if val is None else "yanlış"
    return Sonuc(False, ko, neden, sure, ist)


def esdeger(cv: Cevirici, ad1: str, ad2: str, varsayimlar=(), kutuphane1=None, kutuphane2=None,
            zaman_asimi_ms=60_000) -> Sonuc:
    """K2: iki tanım her girdide aynı sonucu veriyor mu (null dahil; hata koşulları dahil)?"""
    a = cv.tanim(ad1, kutuphane1)
    b = cv.tanim(ad2, kutuphane2)
    ha, hb = cv.hata_kosulu(ad1, kutuphane1), cv.hata_kosulu(ad2, kutuphane2)
    farkli = z3.Or(ha != hb, z3.And(z3.Not(ha), fark(a, b)))
    import time

    t0 = time.perf_counter()
    ko, ist = _coz(farkli, [*varsayimlar, *cv.kisitlar], cv.serbest, zaman_asimi_ms)
    sure = (time.perf_counter() - t0) * 1000
    return Sonuc(ko is None, ko, None if ko is None else "fark", sure, ist)


def iki_kopya(elm_dizini, kutuphane, ortak=(), uyum="spec", soyut=("Girdi", "Data"), **kw):
    """İlişkisel özellikler (monotonluk, null güvenliği) için aynı mantığın iki bağımsız kopyası.
    Kısıtlar: c1.kisitlar + c2.kisitlar (gecerli_kalmali'ya verilir)."""
    c1 = Cevirici(elm_dizini, kutuphane, soyut=soyut, ek="__1", ortak=ortak, uyum=uyum, **kw)
    c2 = Cevirici(elm_dizini, kutuphane, soyut=soyut, ek="__2", ortak=ortak, uyum=uyum, **kw)
    return c1, c2


def gecerli_kalmali(hedef_ihlal, varsayimlar, serbest, zaman_asimi_ms=60_000, kisitlar=()) -> Sonuc:
    """Genel ilişkisel denetim: `hedef_ihlal` karşılanabilir mi? Karşılanamazsa özellik kanıtlanmıştır.
    kisitlar: kopyaların ortam kısıtları (c1.kisitlar + c2.kisitlar)."""
    import time

    t0 = time.perf_counter()
    ko, ist = _coz(hedef_ihlal, [*varsayimlar, *kisitlar], serbest, zaman_asimi_ms)
    return Sonuc(ko is None, ko, None if ko is None else "ihlal", (time.perf_counter() - t0) * 1000, ist)


# ---- karşı örneği motorda yeniden oynatma ----
def yeniden_oynat(sonuc: Sonuc, kutuphane: str, tanim: str, cv: Cevirici, stub_uret, motor) -> dict:
    """Karşı örneği referans motorda çalıştırıp sınıflar.

    stub_uret(atama) -> {kütüphane_adı: cql_metni}; motor(kutuphane, [tanim], vakalar) -> sonuç listesi.
    Sınıflar: "gercek" (motor da ihlal ediyor), "motorda_yok" (motor özelliği sağlıyor: soyutlama ya da
    motor/spesifikasyon ayrışması; uyum kipiyle ayrıştırılır).
    """
    if sonuc.kanitlandi:
        return {"sinif": None}
    vaka = {"id": "ko", "kaynaklar": stub_uret(sonuc.karsi_ornek)}
    r = motor(kutuphane, [tanim], [vaka])[0]
    mj = r["degerler"].get(tanim) if not r["hata"] else {"t": "HATA", "v": r["hata"]}
    motor_ihlal = (mj is None or mj.get("t") == "HATA" or (mj.get("t") == "Boolean" and mj.get("v") is False))
    return {"sinif": "gercek" if motor_ihlal else "motorda_yok", "motor": mj, "z3_neden": sonuc.neden}
