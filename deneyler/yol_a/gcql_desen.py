"""google/cql (üçüncü soy) ile OpT0–OpT2 ve OpT5 uyuşmazlıklarının adlandırılmış desenlere bağlanması.

ceviri_dogrulama.py ile aynı vektörler (aynı tohum ve rastgele sayı) üretilir, motor google-cql çalıştırılır ve
Z3 kâhininden sapan her (tanım, vektör) çifti aşağıdaki desenlerden birine bağlanır. Her desen yalnız kendi girdi
koşulunda geçerlidir; bağlanamayan sapma "aciklanamayan" sayılır (hedef 0).

Desenler:
  DESTEK_YOK                 motor ifadeyi desteklemiyor: "unsupported expression" (ör. DurationBetween) ya da
                             tanımı ayrıştıramıyor (ör. same hour as: SameAs aşırı yüklemesi çözülemiyor)
  D2_GECERSIZ_ARALIK         başlangıcı bitişinden sonra olan aralık hata vermiyor (cql-execution ile ortak)
  G1_SAAT_ALTI_GECEN_SURE    difference in hours: sınır sayısı yerine geçen tam saat sayısı
  G2_NULL_SINIR_NULL         aralığın bir ucu null iken bilinen uç sonucu belirlese de sonuç null
  G3_ACIK_SINIR_CIFT_DISLAMA Date/DateTime açık sınır iki kez dışlanıyor: açık alt sınırın ardılı ve açık üst
                             sınırın öncülü aralığın dışında sayılıyor
  G8_MESAJ_NULL_HATA         Message: koşul ya da önem null iken iç hata (Ek B: koşul doğru değilse işlem yapılmaz;
                             önem yoksa 'Message' varsayılır)
OpT5 (tarih işlemleri; vektörler ceviri_dogrulama_t5 ile aynı yoldan, tohum 5):
  G5_TASMA_ARALIK_DISI       0001-9999 dışına taşan tarih aritmetiği hata yerine aralık dışı değer (@10000-..., @0000-...,
                             @-0001-...)
  G5_TASMA_YAYILIMI          aynı taşma aralık sınırında: hata yerine, taşan sınırla tutarlı Boolean
  G6_AY_SONU_KIRPMASIZ       ay/yıl ekleme Go AddDate kuralıyla: taşan gün sonraki aya aktarılıyor (ayrıca DIn, DInOpen,
                             SonBirAy aralık sınırlarına yayılımı)
  G3_ACIK_SINIR_CIFT_DISLAMA DInOpen: açık sınırın ardılı/öncülü dışlanıyor (G3+G6: ikisi birlikte)
  G9_HAFTA_ALGORITMASI       difference in weeks: motorun kendi algoritması (negatif fark desteklenmiyor; DateTime'da gün
                             sayısı süreden)
  G1b_GUN_SINIRI_1970_ONCESI difference in days (DateTime): epoch'a göre gün sayısı sıfıra doğru kesiliyor
  G10_YAS_ALGORITMASI        CalculateAge*: yıl/ay için ay-gün karşılaştırması (ay sonu ve 29 Şubat kırpması yok, saat yok
                             sayılıyor), hafta/gün için geçen süre
  G14_SURE_DOYGUNLUGU        gün/hafta farkı ve gün/hafta yaşı time.Time.Sub ile: time.Duration ±(2^63-1) ns'de (yaklaşık
                             ±292 yıl) doyuyor; 1677-09-21 öncesi ya da 2262-04-11 sonrası tarihte yanlış (motor değeri
                             doygunluk öykünülerek hesaplanır, doymamış değerden farklı olmalı)
  G15_ARDIL_SINIRDA_HATA     successor/predecessor tipin en büyük/en küçük değerinde hata (CQL 2.0.0 Ek B: null). Google'ın
                             CI'daki cql-tests kopyası eski: o kopyada bu testler hata bekliyor (invalid="true")
  DUZENEK_SIFIR_ZAMAN        değerlendirme anı 0001-01-01T00:00:00Z: Go'da sıfır zaman, motor "verilmedi" sayıp duvar
                             saatini kullanıyor (düzenek sınırı, motor ayrışması değil)
  (t5) ...                   ceviri_dogrulama_t5.siniflandir'in motor bağımsız desenleri (ör. D2_GECERSIZ_ARALIK)

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/gcql_desen.py [--kutuphane OpT0 OpT1 OpT2]
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/gcql_desen.py --kutuphane OpT5 --tohum 5 --rastgele 200
      --json ../deneyler/yol_a/gcql/desen_opt5.json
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
from collections import Counter
from pathlib import Path

SMT = Path(__file__).resolve().parents[2] / "smt"
sys.path.insert(0, str(SMT / "cevirici"))
import ceviri_dogrulama as t01  # noqa: E402
import ceviri_dogrulama_t5 as t5  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402

H = 3_600_000
MOTOR = "google-cql"


def _g(atama, ad):
    return atama.get(f"Girdi.{ad}")


def _yok(*x):
    return any(v is None for v in x)


# D2: tanım -> girdilerden "aralık geçersiz mi?" (kapalı uç olduğu gibi, açık Integer alt uç +1, açık DateTime üst uç -1 ms)
GECERSIZ = {
    "IntInOpenNull": lambda a: not _yok(_g(a, "Y")) and _g(a, "Y") + 1 > 9,
    "Start1": lambda a: not _yok(_g(a, "X"), _g(a, "Y")) and _g(a, "X") > _g(a, "Y"),
    "EndT": lambda a: not _yok(_g(a, "T1"), _g(a, "T2")) and _g(a, "T1") > _g(a, "T2") - 1,
    "IkiSinirVeri": lambda a: not _yok(_g(a, "T1"), _g(a, "T2")) and _g(a, "T1") > _g(a, "T2"),
    "IntTekNull": lambda a: not _yok(_g(a, "Y")) and _g(a, "Y") > 10,
    "IntIkiAcik": lambda a: not _yok(_g(a, "Y")) and _g(a, "Y") + 1 > 9,
}
for _ad in ("Ic", "AndHata", "AndHataTers", "OrHata", "ImpliesHata", "IfHata", "CaseHata", "CoalesceHata",
            "RefHata", "IsNullHata"):
    GECERSIZ[_ad] = lambda a: not _yok(_g(a, "Y")) and _g(a, "Y") > 5

# G2: tanım -> aralığın null ucu var mı?
NULL_UC = {
    "IntInOpenNull": lambda a: _g(a, "Y") is None,
    "IntIkiAcik": lambda a: _g(a, "Y") is None,
    "TekNullAcik": lambda a: True,
}

# G3: tanım -> (nokta, açık alt sınırın ardılı ya da None, açık üst sınırın öncülü ya da None)
ACIK_SINIR = {
    "WithinOpen": lambda a: (_g(a, "T2"), _g(a, "T1") + 1, _g(a, "T1") + 24 * H - 1),
    "WithinHalf": lambda a: (_g(a, "T2"), None, _g(a, "T1") + 24 * H - 1),
}

# G8: tanım -> Message koşulu ya da önemi null mu (ve koşul yanlış değil mi)?
MESAJ_NULL = {
    "MesajHata": lambda a: _g(a, "B1") is None,
    "MesajUyari": lambda a: _g(a, "B1") is None,
    "MesajOnemNull": lambda a: _g(a, "B1") is not False,
    "MesajSonraki": lambda a: _g(a, "X") is None,
}


def _trunc(a, b):
    q = abs(a) // b
    return q if a >= 0 else -q


def siniflandir(ad, atama, z, z_hata, mj, m_hata, m):
    if isinstance(mj, dict) and mj.get("t") == "DERLEME":  # motor tanımı ayrıştıramıyor (ör. same hour as)
        return "DESTEK_YOK"
    if m_hata and "unsupported expression" in str(mj.get("v")):
        return "DESTEK_YOK"
    if z_hata and not m_hata and ad in GECERSIZ and GECERSIZ[ad](atama):
        return "D2_GECERSIZ_ARALIK"
    if ad == "DiffH" and not z_hata and not m_hata and not _yok(_g(atama, "T1"), _g(atama, "T2")):
        if m == _trunc(_g(atama, "T2") - _g(atama, "T1"), H):
            return "G1_SAAT_ALTI_GECEN_SURE"
    if not z_hata and not m_hata and m is None and z is not None and ad in NULL_UC and NULL_UC[ad](atama):
        return "G2_NULL_SINIR_NULL"
    if not z_hata and not m_hata and z is True and m is False and ad in ACIK_SINIR \
            and not _yok(_g(atama, "T1"), _g(atama, "T2")):
        nokta, ardil, oncul = ACIK_SINIR[ad](atama)
        if nokta in (ardil, oncul):
            return "G3_ACIK_SINIR_CIFT_DISLAMA"
    if m_hata and not z_hata and ad in MESAJ_NULL and MESAJ_NULL[ad](atama):
        return "G8_MESAJ_NULL_HATA"
    return None


# ---- OpT5: motorun koddaki kuralları (google/cql b9169cc; interpreter/operator_arithmetic.go, operator_datetime.go,
# operator_clinical.go) ----
DK = t5.DK


def go_ekle_gun(g, ay):
    """time.Time.AddDate(0, ay, 0) Date gün sayısında: taşan gün sonraki aya geçer. 0001-9999 dışı -> None."""
    d = t5.tarih(g)
    top = d.year * 12 + d.month - 1 + ay
    y, m = top // 12, top % 12 + 1
    if not 1 <= y <= 9999:
        return None
    try:
        return t5.gun(dt.date(y, m, 1)) + d.day - 1
    except (ValueError, OverflowError):
        return None


def go_ekle_ms(x, ay):
    g = go_ekle_gun(x // DK, ay)
    return None if g is None else g * DK + x % DK


def spec_ekle_gun(g, ay):
    try:
        return t5.gun(t5._ekle(t5.tarih(g), ay, "Month"))
    except ValueError:
        return None


def _hg(d):  # Go Weekday: Pazar 0
    return (d.weekday() + 1) % 7


GO_SURE_ALT, GO_SURE_UST = -2 ** 63, 2 ** 63 - 1
EPOCH = dt.datetime(1970, 1, 1)


def saat_tam(a, b):
    return (b - a).total_seconds() / 3600


def saat_go(a, b):
    """time.Time.Sub(b, a).Hours(): süre int64 nanosaniye, sınırda doyar (Go belgesi: "the maximum (or minimum)
    duration will be returned")."""
    ns = (b - a) // dt.timedelta(microseconds=1) * 1000
    return max(GO_SURE_ALT, min(GO_SURE_UST, ns)) / 3_600_000_000_000


def go_hafta(a, b, saat=saat_tam):
    """dateTimeDifference WEEK: gün farkı süreden (sıfıra doğru), Pazar sınırı yalnız pozitif yönde."""
    fark = int(saat(a, b) / 24)
    la, lb = _hg(a), _hg(b)
    if fark < 7 and lb < la:
        return 1
    if fark < 7:
        return 0
    return int((fark - (7 - la)) / 7) + 1


def go_gun(a_ms, b_ms):
    """dateTimeDifference DAY: epoch'tan gün sayısı int(saat / 24), sıfıra doğru."""
    return int(b_ms / DK) - int(a_ms / DK)


def go_gun_an(a, b, saat=saat_tam):
    """go_gun, anlar (datetime) üzerinden; saat=saat_go ile doygunluk dahil."""
    return int(saat(EPOCH, b) / 24) - int(saat(EPOCH, a) / 24)


def go_yas(a, b, p, saat=saat_tam):
    """calculateAgeAt: a doğum, b tarih (datetime)."""
    if p == "Y":
        if b.month > a.month or (b.month == a.month and b.day >= a.day):
            return b.year - a.year
        return b.year - a.year - 1
    if p == "M":
        m = 12 * (b.year - a.year) + b.month - a.month
        return m - 1 if b.day < a.day else m
    s = saat(a, b)
    return int(s / 24 / 7) if p == "W" else int(s / 24)


GO_EKLE = {"DPlus1Mo": ("D1", 1), "DPlus1Y": ("D1", 12), "DMinus13Mo": ("D1", -13), "DTPlusMo": ("T1", 1),
           "DTMinusY": ("T1", -12)}
YAS = {"AgeY": ("D1", "D2", "Y"), "AgeMo": ("D1", "D2", "M"), "AgeWk": ("D1", "D2", "W"), "AgeD": ("D1", "D2", "D"),
       "AgeYToday": ("D1", "BUGUN", "Y"), "AgeLit": ("LIT", "D1", "Y"), "DTAgeY": ("T1", "SIMDI", "Y"),
       "DTAgeMoNow": ("T1", "SIMDI", "M")}
HAFTA = {"DiffWk": ("D1", "D2"), "DTDiffWk": ("T1", "SIMDI")}
GUN = {"DiffD": ("D1", "D2"), "DTDiffD": ("T1", "SIMDI")}
SIFIR_ZAMAN = -62135596800000  # 0001-01-01T00:00:00Z, Unix ms
LIT2000 = t5.gun(dt.date(2000, 2, 29))


def _v5(v, ad):
    """Vektörden değer ve tip: Date -> gün sayısı, DateTime -> UTC ms."""
    if ad == "SIMDI":
        return v.get(t5.SIMDI), True
    if ad == "BUGUN":
        return v.get(t5.SIMDI) // DK, False
    if ad == "LIT":
        return LIT2000, False
    return v.get(f"{t5.GIRDI}.{ad}"), ad == "T1"


def _g14(ad, v, m):
    """G14: motor değeri doygun süreyle hesaplanan değere eşit ve doymamış değerden farklı."""
    if not isinstance(m, int) or isinstance(m, bool):
        return False
    for tablo, f in ((HAFTA, go_hafta), (GUN, go_gun_an)):
        if ad in tablo:
            (x, xdt), (y, ydt) = _v5(v, tablo[ad][0]), _v5(v, tablo[ad][1])
            if x is None or y is None:
                return False
            a, b = t5._an(x, xdt), t5._an(y, ydt)
            return m == f(a, b, saat_go) and f(a, b, saat_go) != f(a, b)
    if ad in YAS and YAS[ad][2] in ("W", "D"):
        (x, xdt), (y, ydt) = _v5(v, YAS[ad][0]), _v5(v, YAS[ad][1])
        if x is None or y is None:
            return False
        a, b = t5._an(x, xdt), t5._an(y, ydt)
        p = YAS[ad][2]
        return m == go_yas(a, b, p, saat_go) and go_yas(a, b, p, saat_go) != go_yas(a, b, p)
    return False


def siniflandir_t5(ad, v, z, z_hata, mj, m_hata, m):
    if isinstance(mj, dict) and mj.get("t") == "DERLEME":
        return "DESTEK_YOK"
    if m_hata and "unsupported expression" in str(mj.get("v")):
        return "DESTEK_YOK"
    if v.get(t5.SIMDI) == SIFIR_ZAMAN:
        return "DUZENEK_SIFIR_ZAMAN"
    if ad in ("DSucc", "DPred") and z is None and not z_hata and m_hata and \
            "already a " + ("max" if ad == "DSucc" else "min") + " value" in str(mj.get("v")):
        return "G15_ARDIL_SINIRDA_HATA"
    if not z_hata and not m_hata and _g14(ad, v, m):
        return "G14_SURE_DOYGUNLUGU"
    if z_hata and not m_hata and isinstance(m, tuple) and m[0] == "ARALIK_DISI":
        return "G5_TASMA_ARALIK_DISI"
    d1, d2 = _v5(v, "D1")[0], _v5(v, "D2")[0]
    bugun = v[t5.SIMDI] // DK
    if z_hata and not m_hata and isinstance(m, bool):
        # Taşan sınır 0001-9999 dışında kalıyor (@10000-..., @0000-...); her geçerli tarih o sınırın içinde. Motor
        # değeri buna göre: DIn = D2 >= D1; DInOpen = D2 > D1 + 1 (G3'ün çift dışlaması dahil); SonBirAy = D1 <= bugün.
        if ad == "DIn" and d1 is not None and d2 is not None and t5._tasar(d1, 1, "Month") and m == (d2 >= d1):
            return "G5_TASMA_YAYILIMI"
        if ad == "DInOpen" and d1 is not None and d2 is not None and t5._tasar(d1, 1, "Month") \
                and m == (d2 > d1 + 1):
            return "G5_TASMA_YAYILIMI"
        if ad == "SonBirAy" and d1 is not None and t5._tasar(bugun, -1, "Month") and m == (d1 <= bugun):
            return "G5_TASMA_YAYILIMI"
    if z_hata or m_hata:
        k = t5.siniflandir(ad, v, "HATA" if z_hata else z, z_hata, "HATA" if m_hata else m, m_hata)
        return f"(t5) {k}" if k else None
    if ad in GO_EKLE:
        x, dt_mi = _v5(v, GO_EKLE[ad][0])
        if x is not None and m == (go_ekle_ms if dt_mi else go_ekle_gun)(x, GO_EKLE[ad][1]):
            return "G6_AY_SONU_KIRPMASIZ"
    if ad == "DIn" and isinstance(m, bool) and d1 is not None and d2 is not None:
        hi = go_ekle_gun(d1, 1)
        if hi is not None and m == (d1 <= d2 <= hi):
            return "G6_AY_SONU_KIRPMASIZ"
    if ad == "DInOpen" and isinstance(m, bool) and d1 is not None and d2 is not None:
        go_hi, sp_hi = go_ekle_gun(d1, 1), spec_ekle_gun(d1, 1)
        if sp_hi is not None and m == (d1 + 1 < d2 < sp_hi - 1):
            return "G3_ACIK_SINIR_CIFT_DISLAMA"
        if go_hi is not None and m == (d1 < d2 < go_hi):
            return "G6_AY_SONU_KIRPMASIZ"
        if go_hi is not None and m == (d1 + 1 < d2 < go_hi - 1):
            return "G3+G6"
    if ad == "SonBirAy" and isinstance(m, bool) and d1 is not None:
        lo = go_ekle_gun(bugun, -1)
        if lo is not None and m == (lo <= d1 <= bugun):
            return "G6_AY_SONU_KIRPMASIZ"
    if ad in HAFTA and isinstance(m, int) and not isinstance(m, bool):
        (x, xdt), (y, ydt) = _v5(v, HAFTA[ad][0]), _v5(v, HAFTA[ad][1])
        if x is not None and y is not None and m == go_hafta(t5._an(x, xdt), t5._an(y, ydt)):
            return "G9_HAFTA_ALGORITMASI"
    if ad == "DTDiffD" and isinstance(m, int) and not isinstance(m, bool):
        x = _v5(v, "T1")[0]
        if x is not None and m == go_gun(x, v[t5.SIMDI]):
            return "G1b_GUN_SINIRI_1970_ONCESI"
    if ad in YAS and isinstance(m, int) and not isinstance(m, bool):
        (x, xdt), (y, ydt) = _v5(v, YAS[ad][0]), _v5(v, YAS[ad][1])
        if x is not None and y is not None and m == go_yas(t5._an(x, xdt), t5._an(y, ydt), YAS[ad][2]):
            return "G10_YAS_ALGORITMASI"
    k = t5.siniflandir(ad, v, z, z_hata, m, m_hata)
    return f"(t5) {k}" if k else None


def calis_t5(tohum, n_rastgele):
    """ceviri_dogrulama_t5._dogrula ile aynı vektörler (carpim 400)."""
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import uc_motor_kahin as u
    rng = random.Random(tohum)
    elm = Path(tempfile.mkdtemp(prefix="elm_gdesen5_"))
    try:
        subprocess.run(["node", str(t01.ARAC), "cevir", "--dir", str(t01.CQL), "--out", str(elm), t5.GIRDI,
                        t5.KUTUPHANE], check=True, capture_output=True, cwd=t01.ARAC.parent)
        kut, terimler, essiz, vakalar = u.vektorler_t5(elm, rng, n_rastgele)[:4]
        ifadeler = list(terimler)
        sonuc = t01.motoru_calistir(kut, ifadeler, vakalar, motor=MOTOR, ortam={"TZ": "UTC"})
        desen, tanim_desen, ornek, mesajlar = Counter(), {}, {}, Counter()
        karsilastirma = sapma = motor_hatasi = 0
        for v, r in zip(essiz, sonuc):
            if r["hata"]:
                motor_hatasi += 1
                continue
            for ad in ifadeler:
                d, serbest, hata = terimler[ad]
                mj = r["degerler"].get(ad)
                atama = {a: v.get(a) for a in serbest}
                karsilastirma += 1
                z_hata = degerlendir(D("Boolean", t01.F, hata), atama, serbest)
                m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
                z = None if z_hata else degerlendir(d, atama, serbest)
                m = None if m_hata else t5.motor_degeri(mj)
                ok = (z_hata == m_hata) if (z_hata or m_hata) else t01.esit(z, m)
                if ok:
                    continue
                sapma += 1
                k = siniflandir_t5(ad, v, z, z_hata, mj, m_hata, m) or "aciklanamayan"
                if m_hata:
                    mesajlar[str(mj.get("v"))[-90:]] += 1
                desen[k] += 1
                tanim_desen.setdefault(ad, Counter())[k] += 1
                if len(ornek.setdefault(f"{ad}|{k}", [])) < 3:
                    ornek[f"{ad}|{k}"].append({"girdi": t5._okunur(v, serbest), "z3": "HATA" if z_hata else str(z),
                                               "motor": str(mj)})
        return {"kutuphane": kut, "motor_surumu": t01.motor_surumu(MOTOR), "tohum": tohum, "rastgele": n_rastgele,
                "vaka": len(essiz), "tanim": len(ifadeler), "karsilastirma": karsilastirma, "sapma": sapma,
                "motor_hatasi": motor_hatasi, "desen": dict(desen),
                "tanim_desen": {a: dict(c) for a, c in sorted(tanim_desen.items())},
                "hata_iletileri": dict(mesajlar.most_common(10)), "ornek": ornek}
    finally:
        shutil.rmtree(elm, ignore_errors=True)


def calis(kutuphane, tohum, n_rastgele, motor=MOTOR, sinifla=None):
    """ceviri_dogrulama._dogrula ile aynı vektör üretimi (aynı sıra ve aynı rng çağrıları).

    motor ve sinifla başka motorlar için (js_desen_t012.py): sinifla(ad, atama, z, z_hata, mj, m_hata, m, ctx);
    ctx = {"elm": ELM dizini, "kutuphane": ad}. Verilmezse google-cql ve siniflandir."""
    rng = random.Random(tohum)
    elm_dizini = Path(tempfile.mkdtemp(prefix="elm_gdesen_"))
    try:
        subprocess.run(["node", str(t01.ARAC), "cevir", "--dir", str(t01.CQL), "--out", str(elm_dizini), "Girdi",
                        kutuphane], check=True, capture_output=True, cwd=t01.ARAC.parent)
        elm = json.loads((elm_dizini / f"{kutuphane}.json").read_text(encoding="utf-8"))["library"]
        degiskenler = t01.tum_degiskenler(kutuphane)
        terimler, vektorler = {}, []
        for s in elm["statements"]["def"]:
            ad = s["name"]
            if s.get("type") == "FunctionDef":
                continue
            cv = Cevirici(elm_dizini, kutuphane, uyum="spec")
            try:
                d = cv.tanim(ad)
            except AltKumeDisi:
                continue
            terimler[ad] = (d, cv.serbest, cv.hata_kosulu(ad))
            sabitler = t01.literaller(s["expression"], set())
            kullanilan = {a: x.tip for a, x in cv.serbest.items()}
            listeler = [[(a, v) for v in t01.adaylar(t, sabitler, rng)] for a, t in kullanilan.items()]
            carpim = list(itertools.product(*listeler))
            if len(carpim) > 400:
                carpim = rng.sample(carpim, 400)
            for c in carpim:
                vektorler.append(t01.rastgele_tamamla(dict(c), degiskenler, rng))
            for v in t01.cozucu_vektorleri(d, cv.serbest, rng=rng, hata=terimler[ad][2]):
                vektorler.append(t01.rastgele_tamamla(v, degiskenler, rng))
        for _ in range(n_rastgele):
            vektorler.append(t01.rastgele_tamamla({}, degiskenler, rng))
        gorulen, essiz = set(), []
        for v in vektorler:
            k = tuple(sorted((a, str(x)) for a, x in v.items()))
            if k not in gorulen:
                gorulen.add(k)
                essiz.append(v)
        vakalar = []
        for i, v in enumerate(essiz):
            kaynak = {"Girdi": t01.stub_girdi(v)}
            pm = t01.cql_metni_param(kutuphane, v)
            if pm:
                kaynak[kutuphane] = pm
            vakalar.append({"id": str(i), "kaynaklar": kaynak})
        ifadeler = list(terimler)
        sonuc = t01.motoru_calistir(kutuphane, ifadeler, vakalar, motor=motor)
        ctx = {"elm": elm_dizini, "kutuphane": kutuphane}

        desen, tanim_desen, ornek = Counter(), {}, {}
        karsilastirma = sapma = motor_hatasi = 0
        mesajlar = Counter()
        for v, r in zip(essiz, sonuc):
            if r["hata"]:
                motor_hatasi += 1
                continue
            for ad in ifadeler:
                d, serbest, hata = terimler[ad]
                mj = r["degerler"].get(ad)
                atama = {a: v.get(a) for a in serbest}
                karsilastirma += 1
                z_hata = degerlendir(D("Boolean", t01.F, hata), atama, serbest)
                m_hata = isinstance(mj, dict) and mj.get("t") == "HATA"
                z = None if z_hata else degerlendir(d, atama, serbest)
                m = None if m_hata else t01.motor_degeri(mj)
                ok = (z_hata == m_hata) if (z_hata or m_hata) else t01.esit(z, m)
                if ok:
                    continue
                sapma += 1
                k = (siniflandir(ad, atama, z, z_hata, mj, m_hata, m) if sinifla is None
                     else sinifla(ad, atama, z, z_hata, mj, m_hata, m, ctx)) or "aciklanamayan"
                if m_hata:
                    mesajlar[str(mj.get("v"))[-90:]] += 1
                desen[k] += 1
                tanim_desen.setdefault(ad, Counter())[k] += 1
                if len(ornek.setdefault(f"{ad}|{k}", [])) < 2:
                    ornek[f"{ad}|{k}"].append({
                        "girdi": {a: (t01.ms_to_cql(x) if serbest[a].tip == "DateTime" and x is not None else str(x))
                                  for a, x in atama.items()},
                        "z3": "HATA" if z_hata else str(z), "motor": str(mj)})
        return {"kutuphane": kutuphane, "motor_surumu": t01.motor_surumu(motor), "tohum": tohum,
                "rastgele": n_rastgele, "vaka": len(essiz), "tanim": len(ifadeler), "karsilastirma": karsilastirma,
                "sapma": sapma, "motor_hatasi": motor_hatasi, "desen": dict(desen),
                "tanim_desen": {a: dict(c) for a, c in sorted(tanim_desen.items())},
                "hata_iletileri": dict(mesajlar.most_common(10)), "ornek": ornek}
    finally:
        shutil.rmtree(elm_dizini, ignore_errors=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--kutuphane", nargs="+", default=["OpT0", "OpT1", "OpT2"])
    ap.add_argument("--tohum", type=int, default=1)
    ap.add_argument("--rastgele", type=int, default=100)
    ap.add_argument("--json", default=str(Path(__file__).resolve().parent / "gcql" / "desen_opt012.json"))
    a = ap.parse_args()
    tum = []
    for k in a.kutuphane:
        r = calis_t5(a.tohum, a.rastgele) if k == "OpT5" else calis(k, a.tohum, a.rastgele)
        tum.append(r)
        print(f"== {k} [{r['motor_surumu']}]: vaka {r['vaka']}, tanım {r['tanim']}, karşılaştırma "
              f"{r['karsilastirma']}, sapma {r['sapma']}, açıklanamayan {r['desen'].get('aciklanamayan', 0)}, "
              f"motor hatası {r['motor_hatasi']}")
        for d, c in sorted(r["desen"].items()):
            print(f"   {d:28s} {c}")
        for ad, c in r["tanim_desen"].items():
            print(f"     {ad:16s} {c}")
        for m, c in r["hata_iletileri"].items():
            print(f"   ileti x{c}: {m}")
    Path(a.json).write_text(json.dumps(tum, indent=1, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
