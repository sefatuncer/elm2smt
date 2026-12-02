"""ELM (JSON) -> Z3 çevirici, v1.

Desteklenen alt küme ve semantik kararlar (özet):
- Her değer (null mu, değer) çiftidir. Mantık Kleene semantiğiyle çalışır.
- Integer -> Int (32 bit; taşma null), Decimal -> Real (aralık dışı null; 8 hane yuvarlama yok),
  Boolean -> Bool, String -> String. Dize işlemleri (v0.2): Z3 dize kuramında karşılığı olanlar tam
  (Concatenate, Combine, Length, Indexer, StartsWith, EndsWith, PositionOf, LastPositionOf, Substring,
  Integer/Boolean ToString); olmayanlar yorumlanmamış fonksiyon (Upper, Lower, Matches, ReplaceMatches,
  diğer tiplerin ToString'i): eşitlik korunur, içerik modellenmez.
- DateTime -> Int (UTC milisaniye; ofsetsiz literal için değerlendirme dilimi UTC varsayılır). Yalnız tam hassasiyet.
- Date -> Int (1970-01-01'den bu yana gün; proleptik Gregoryen takvim). Yalnız gün hassasiyeti. Yıl/ay süreleri ve
  eklemeleri CQL Ek H tanımıyla (hedef ayda gün yoksa ayın son günü). Gün ve üstü takvim sınırına bağlı DateTime
  işlemleri bütün değerlerin UTC olduğunu varsayar (V2: tek saat dilimi); sıfır olmayan ofsetli literalle
  birlikte alt küme dışı.
- Quantity yalnız statik birimle; Date/DateTime +/- sabit tamsayı süre (yıl ve ay takvimle, altı ms/gün çarpanıyla).
- Interval: statik kapalılık; null sınır CQL semantiğiyle (kapalı null = sınırsız, açık null = bilinmiyor).
  Aralık ilişkileri (included in, overlaps, meets, starts, ends, before/after...) Start/End üzerinden.
- T2: demetler (Tuple, Property), liste işlemleri (Exists, Count, First, Last, SingletonFrom, Length, Indexer),
  Code ve değer kümesi üyeliği (sabit genişletmeyle).
- T3: tek kaynaklı sorgular (where, return [distinct]); liste değerleri en çok k elemanlı sembolik listedir.
  Null kaynaklı sorgunun sonucu null'dur.
- FHIR tipleri (FHIR 4.0.1 ModelInfo, fhir_model.py): ilkel sınıflar System tipine eşlenir; öteki sınıflar
  alanları istendikçe açılan demetlerdir (TembelDemet); seçim tipleri SecimDeger (As/Is). Bulunmayan liste alanı
  null'dur. FHIRHelpers: ilkel dönüşümler özdeşlik, ToCode(Coding) Code kurar; öteki dönüşümler alt küme dışı.
- Soyutlanan kütüphanelere (ör. Data/Girdi) ve parametrelere yapılan referanslar serbest değişkendir.
- Bilinmeyen bir ELM düğümünde sessizce yaklaşıklama yapılmaz: AltKumeDisi fırlatılır.
"""

from __future__ import annotations

import datetime as _dt
import json
import re
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

import z3

SYS = "{urn:hl7-org:elm-types:r1}"
T, F = z3.BoolVal(True), z3.BoolVal(False)

# DateTime +/- süre ve hassasiyet için ms çarpanları (sabit saat dilimi varsayımıyla gün = 24 saat).
MS = {
    "millisecond": 1, "milliseconds": 1, "Millisecond": 1,
    "second": 1000, "seconds": 1000, "Second": 1000, "s": 1000,
    "minute": 60_000, "minutes": 60_000, "Minute": 60_000, "min": 60_000,
    "hour": 3_600_000, "hours": 3_600_000, "Hour": 3_600_000, "h": 3_600_000,
    "day": 86_400_000, "days": 86_400_000, "Day": 86_400_000, "d": 86_400_000,
    "week": 604_800_000, "weeks": 604_800_000, "Week": 604_800_000, "wk": 604_800_000,
}
EPOCH = _dt.datetime(1970, 1, 1)
# CQL nokta tiplerinin uç değerleri (Start/End null-kapalı sınırlar, MinValue/MaxValue, taşma).
MIN_DEGER = {"Integer": -(2**31), "DateTime": int((_dt.datetime(1, 1, 1) - EPOCH).total_seconds() * 1000),
             "Decimal": Fraction("-99999999999999999999.99999999")}
MAX_DEGER = {"Integer": 2**31 - 1, "DateTime": int((_dt.datetime(9999, 12, 31, 23, 59, 59, 999000) - EPOCH).total_seconds() * 1000),
             "Decimal": Fraction("99999999999999999999.99999999")}
# Ardıl/öncül adımı. Decimal için CQL 1.5.3'teki sabit 10^-8 (2.0'da argümanın hassasiyetine bağlı).
ADIM = {"Integer": 1, "DateTime": 1, "Decimal": Fraction(1, 10**8)}
# Date: 1970-01-01'den bu yana gün sayısı (proleptik Gregoryen takvim; yalnız gün hassasiyeti).
GUN_MS = 86_400_000
_EPOCH_GUN = _dt.date(1970, 1, 1).toordinal()
MIN_DEGER["Date"] = _dt.date(1, 1, 1).toordinal() - _EPOCH_GUN
MAX_DEGER["Date"] = _dt.date(9999, 12, 31).toordinal() - _EPOCH_GUN
ADIM["Date"] = 1
# Takvim süresi birimleri (Date ve DateTime aritmetiği; UCUM 'a' ve 'mo' kesin süredir, takvimle toplanmaz).
TAKVIM_BIRIM = {"year": "Year", "years": "Year", "month": "Month", "months": "Month", "week": "Week",
                "weeks": "Week", "wk": "Week", "day": "Day", "days": "Day", "d": "Day"}

# Uyum kipleri. "spec": CQL 1.5.3/2.0.0 spesifikasyonu (varsayılan). "cqf-js": @cqframework/cql 5.8.0 motorunun
# gözlenen davranışı: iki sınırı da null olan aralık seçicisi null döner (D1; spesifikasyonda en geniş aralık).
UYUM_KIPLERI = ("spec", "cqf-js")

# FHIR ilkel -> System eşlemesi altında özdeş olan FHIRHelpers dönüşümleri ve dönüş tipleri.
# Öteki dönüşümler (ToConcept, ToQuantity, ToInterval, ToRatio...) FHIR değerinde alt küme dışıdır.
_FHIRHELPERS_OZDES = {"ToString": "String", "ToBoolean": "Boolean", "ToInteger": "Integer", "ToDecimal": "Decimal",
                      "ToDateTime": "DateTime", "ToDate": "Date", "ToTime": "Time", "ToCode": "Code"}


class AltKumeDisi(Exception):
    """Desteklenmeyen ELM yapısı."""


@dataclass
class D:
    """Sembolik CQL değeri.

    v alanı tipe göre: skaler -> Z3 terimi; Interval -> (lo: D, hi: D, lowClosed, highClosed);
    List -> [(mevcut: Bool, eleman: D), ...] (en çok k eleman; mevcut olmayanlar listede yok sayılır);
    Tuple -> {alan: D}; Code -> (sistem: String, kod: String); ValueSet/CodeSystem -> url (str).
    """

    tip: str  # Boolean | Integer | Decimal | String | DateTime | Quantity | Interval | List | Tuple | Code | Any
    nul: z3.BoolRef
    v: object = None
    birim: str | None = None  # Quantity
    nokta: str | None = None  # Interval nokta tipi / List eleman tipi


def _sort(tip):
    return {
        "Boolean": z3.BoolSort(), "Integer": z3.IntSort(), "Decimal": z3.RealSort(),
        "String": z3.StringSort(), "DateTime": z3.IntSort(), "Quantity": z3.RealSort(),
        "Date": z3.IntSort(),
    }.get(tip)


def _varsayilan(tip):
    return {
        "Boolean": F, "Integer": z3.IntVal(0), "Decimal": z3.RealVal(0),
        "String": dize_val(""), "DateTime": z3.IntVal(0), "Quantity": z3.RealVal(0),
        "Date": z3.IntVal(0),
    }.get(tip, F)


def null_deger(tip, nokta=None):
    """Tipine uygun null değer. Yapısal tiplerde yapı korunur ki işlemler açabilsin."""
    if tip == "Interval":
        n = nokta or "Any"
        return D("Interval", T, (null_deger(n), null_deger(n), True, True), nokta=nokta)
    if tip == "List":
        return D("List", T, [], nokta=nokta)
    if tip == "Tuple":
        return D("Tuple", T, {})
    if tip == "Code":
        return D("Code", T, (dize_val(""), dize_val("")))
    return D(tip or "Any", T, _varsayilan(tip))


def tip_adi(n: dict) -> str | None:
    rt = n.get("resultTypeName")
    if rt:
        return rt.split("}")[-1]
    rts = n.get("resultTypeSpecifier")
    if rts and rts.get("type") == "NamedTypeSpecifier":
        return rts["name"].split("}")[-1]
    if rts and rts.get("type") == "IntervalTypeSpecifier":
        return "Interval"
    if rts and rts.get("type") == "ListTypeSpecifier":
        return "List"
    if rts and rts.get("type") == "TupleTypeSpecifier":
        return "Tuple"
    return None


FHIR_NS = "{http://hl7.org/fhir}"


@dataclass(frozen=True)
class FhirSinif:
    """FHIR sınıf tipi. Değeri, alanları istendikçe açılan demettir (TembelDemet)."""

    ad: str  # "FHIR.Observation"


def _mi():
    from fhir_model import varsayilan  # FHIR modeli yalnız gerektiğinde yüklenir

    return varsayilan()


def _ham_ad(ad: str) -> str:
    """ELM tip adı -> 'FHIR.Quantity' / 'System.String'."""
    if ad.startswith(FHIR_NS):
        return "FHIR." + ad[len(FHIR_NS):]
    if ad.startswith(SYS):
        return "System." + ad[len(SYS):]
    return ad


def fhir_yapi(ad: str):
    """'FHIR.X' -> yapı gösterimi.

    İlkel sınıf (string, code, dateTime, kod alt tipleri...) -> değerinin System tipi; FHIRHelpers
    dönüşümleri bu eşleme altında özdeşliktir. Öteki sınıflar (Coding dahil) -> ('Tuple', FhirSinif);
    Coding, Code'a yalnız FHIRHelpers.ToCode ile dönüşür.
    """
    mi = _mi()
    if not mi.var_mi(ad):
        return None
    ilkel = mi.ilkel_tip(ad)
    if ilkel:
        return ilkel
    return ("Tuple", FhirSinif(ad))


def belirtec_yapi(b):
    """fhir_model belirteci -> yapı gösterimi."""
    if b[0] == "Named":
        return b[1].split(".", 1)[1] if b[1].startswith("System.") else fhir_yapi(b[1])
    if b[0] == "List":
        return ("List", belirtec_yapi(b[1]))
    if b[0] == "Choice":
        return ("Choice", tuple((c[1] if c[0] == "Named" else None, belirtec_yapi(c)) for c in b[1]))
    return None


def tip_yapisi(ts):
    """ELM tip belirteci -> 'Integer' | ('List', y) | ('Interval', y) | ('Tuple', ((ad, y), ...))
    | ('Tuple', FhirSinif) | ('Choice', ((tam ad, y), ...))."""
    if not ts:
        return None
    t = ts.get("type")
    if t == "NamedTypeSpecifier":
        if ts["name"].startswith(FHIR_NS):
            return fhir_yapi(_ham_ad(ts["name"]))
        return ts["name"].split("}")[-1]
    if t == "ChoiceTypeSpecifier":
        secenekler = ts.get("choice") or []
        return ("Choice", tuple((_ham_ad(c["name"]) if c.get("type") == "NamedTypeSpecifier" else None,
                                 tip_yapisi(c)) for c in secenekler))
    if t == "ListTypeSpecifier":
        return ("List", tip_yapisi(ts.get("elementType")))
    if t == "IntervalTypeSpecifier":
        return ("Interval", tip_yapisi(ts.get("pointType")))
    if t == "TupleTypeSpecifier":
        return ("Tuple", tuple((e["name"], tip_yapisi(e.get("elementType") or e.get("type")))
                               for e in ts.get("element", [])))
    return None


def dugum_tip_yapisi(n: dict):
    if n.get("resultTypeSpecifier"):
        return tip_yapisi(n["resultTypeSpecifier"])
    rt = n.get("resultTypeName")
    if rt and rt.startswith(FHIR_NS):
        return fhir_yapi(_ham_ad(rt))
    return rt.split("}")[-1] if rt else None


def _yapi_adi(y):
    return y if isinstance(y, str) or y is None else y[0]


class TembelDemet(dict):
    """FHIR sınıf değerinin alanları. Alan ilk istendiğinde üretilir (serbest değişken, null ya da
    iki değerin seçimi); üretim deterministiktir. Modelde olmayan alan sessizce null sayılmaz: AltKumeDisi."""

    def __init__(self, sinif: str, uret):
        super().__init__()
        self.sinif = sinif
        self._uret = uret

    def get(self, k, varsayilan=None):
        if k not in self:
            b = _mi().alanlar(self.sinif).get(k)
            if b is None:
                raise AltKumeDisi(f"FHIR alanı yok: {self.sinif}.{k}")
            self[k] = self._uret(k, belirtec_yapi(b))
        return dict.__getitem__(self, k)


@dataclass
class SecimDeger:
    """FHIR seçim tipi değeri: seçici (Int, seçenek indeksi) ve istendikçe üretilen seçenekler."""

    secim: object
    secenekler: tuple  # ((tam ad, yapı), ...)
    _uret: object
    _bellek: dict = field(default_factory=dict)

    def alt(self, i: int) -> "D":
        if i not in self._bellek:
            self._bellek[i] = self._uret(i)
        return self._bellek[i]

    def indeks(self, ad: str | None):
        for i, (a, _) in enumerate(self.secenekler):
            if a is not None and a == ad:
                return i
        return None


# Coding'in null kodu/sistemi için ayrılmış değer. ToCode sonucu yalnız Coding null ise null'dur; kodu ya da
# sistemi null olan Code hiçbir literal ya da değer kümesi koduyla eşleşmez (motorlarda da böyle), iki null kod
# birbirine denktir. Değer, CQL literallerinde ve değer kümesi açılımlarında geçmeyecek biçimde seçildi.
KOD_YOK = "\x00elm2smt:null\x00"


def _kodlamadan_kod(c: "D") -> "D":
    """FHIRHelpers.ToCode(FHIR.Coding): Code{code, system}; display/version modellenmez."""
    kod, sistem = c.v.get("code"), c.v.get("system")
    for x in (kod, sistem):
        if x.tip != "String":
            raise AltKumeDisi(f"ToCode: {x.tip}")
    yok = dize_val(KOD_YOK)
    return D("Code", c.nul, (z3.If(sistem.nul, yok, sistem.v), z3.If(kod.nul, yok, kod.v)))


def _null_yapi(yapi) -> "D":
    """Yapıya uygun null değer (FHIR sınıflarında alanları da null olan tembel demet)."""
    if isinstance(yapi, tuple):
        if yapi[0] == "Tuple" and isinstance(yapi[1], FhirSinif):
            return D("Tuple", T, TembelDemet(yapi[1].ad, lambda k, y: _null_yapi(y)))
        if yapi[0] == "Choice":
            sec = yapi[1]
            return D("Choice", T, SecimDeger(z3.IntVal(0), sec, lambda i: _null_yapi(sec[i][1])))
        if yapi[0] in ("List", "Interval"):
            return null_deger(yapi[0], _yapi_adi(yapi[1]))
        return null_deger(yapi[0])
    return null_deger(yapi or "Any")


def dogru_mu(x: D):
    return z3.And(z3.Not(x.nul), x.v)


def yanlis_mi(x: D):
    return z3.And(z3.Not(x.nul), z3.Not(x.v))


def kleene_and(a: D, b: D) -> D:
    ta, tb, fa, fb = dogru_mu(a), dogru_mu(b), yanlis_mi(a), yanlis_mi(b)
    return D("Boolean", z3.Not(z3.Or(fa, fb, z3.And(ta, tb))), z3.And(ta, tb))


def kleene_or(a: D, b: D) -> D:
    ta, tb, fa, fb = dogru_mu(a), dogru_mu(b), yanlis_mi(a), yanlis_mi(b)
    return D("Boolean", z3.Not(z3.Or(ta, tb, z3.And(fa, fb))), z3.Or(ta, tb))


def kleene_not(a: D) -> D:
    return D("Boolean", a.nul, z3.Not(a.v))


def _trunc_div(a, b):
    q = z3.If(a >= 0, a, -a) / z3.If(b >= 0, b, -b)  # SMT-LIB div; işlenenler negatif değil
    return z3.If(z3.Xor(a < 0, b < 0), -q, q)


def _floor_div(a, k: int):
    return a / k  # k > 0 için SMT-LIB div tabana yuvarlar


def _z(v):
    return v if isinstance(v, z3.ExprRef) else z3.IntVal(v)


def _artik_yil(y):
    return z3.And(y % 4 == 0, z3.Or(y % 100 != 0, y % 400 == 0))


def _ay_uzunlugu(y, m):
    return z3.If(m == 2, z3.If(_artik_yil(y), 29, 28), z3.If(z3.Or(m == 4, m == 6, m == 9, m == 11), 30, 31))


def _gun_bilesenleri(x):
    """Gün sayısı -> (yıl, ay, gün). H. Hinnant'ın civil_from_days algoritması; SMT-LIB div/mod pozitif bölende
    tabana yuvarlar, bu yüzden negatif günlerde de geçerlidir."""
    z = _z(x) + 719468
    era = z / 146097
    doe = z - era * 146097
    yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    doy = doe - (365 * yoe + yoe / 4 - yoe / 100)
    mp = (5 * doy + 2) / 153
    d = doy - (153 * mp + 2) / 5 + 1
    m = z3.If(mp < 10, mp + 3, mp - 9)
    return yoe + era * 400 + z3.If(m <= 2, 1, 0), m, d


def _gun_sayisi(y, m, d):
    """(yıl, ay, gün) -> gün sayısı (days_from_civil)."""
    y, m, d = _z(y), _z(m), _z(d)
    y2 = y - z3.If(m <= 2, 1, 0)
    era = y2 / 400
    yoe = y2 - era * 400
    doy = (153 * z3.If(m > 2, m - 3, m + 9) + 2) / 5 + d - 1
    return era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468


def _hafta_no(x):
    """Pazar başlangıçlı hafta indeksi (CQL: hafta sınırı Pazar). 1970-01-01 Perşembedir; 1969-12-28 Pazar = 0."""
    return (_z(x) + 4) / 7


def _lex_buyuk(a, b):
    """Sözlük sırasıyla a > b (eşit uzunlukta terim dizileri)."""
    sonuc = z3.BoolVal(False)
    for x, y in reversed(list(zip(a, b))):
        sonuc = z3.Or(x > y, z3.And(x == y, sonuc))
    return sonuc


def _ileri_takvim_suresi(p, a, b):
    """a <= b iken a'dan b'ye tam takvim yılı ya da ayı (a, b: (yıl, ay, gün, gün içi ms)). CQL Ek H tanımı:
    a + n birim, hedef ayda aynı gün yoksa o ayın son günüdür (resmi test: 2012-02-29 -> 2014-02-28 = 2 yıl)."""
    (ya, ma, da, ta), (yb, mb, db, tb) = a, b
    if p == "Year":
        son = _ay_uzunlugu(yb, ma)
        return (yb - ya) - z3.If(_lex_buyuk((ma, z3.If(da > son, son, da), ta), (mb, db, tb)), 1, 0)
    son = _ay_uzunlugu(yb, mb)
    return (yb - ya) * 12 + (mb - ma) - z3.If(_lex_buyuk((z3.If(da > son, son, da), ta), (db, tb)), 1, 0)


def _takvim_suresi(p, gun_a, zaman_a, gun_b, zaman_b):
    """DurationBetween (yıl/ay). İkinci değer öncekiyse sonuç, ters yöndeki sürenin negatifidir."""
    ya, ma, da = _gun_bilesenleri(gun_a)
    yb, mb, db = _gun_bilesenleri(gun_b)
    a, b = (ya, ma, da, _z(zaman_a)), (yb, mb, db, _z(zaman_b))
    ileri = z3.Or(gun_b > gun_a, z3.And(gun_b == gun_a, b[3] >= a[3]))
    return z3.If(ileri, _ileri_takvim_suresi(p, a, b), -_ileri_takvim_suresi(p, b, a))


def _takvim_ekle(gun, adet: int, birim: str):
    """Gün sayısına adet yıl ya da ay ekler; hedef ayda aynı gün yoksa ayın son günü (CQL Tablo 2-P)."""
    y, m, d = _gun_bilesenleri(gun)
    if birim == "Year":
        y2, m2 = y + adet, m
    else:
        top = y * 12 + (m - 1) + adet
        y2, m2 = top / 12, top % 12 + 1
    son = _ay_uzunlugu(y2, m2)
    return _gun_sayisi(y2, m2, z3.If(d > son, son, d))


def _temsil_edilir(tip, v):
    """Değer tipin aralığında mı (taşma -> null; CQL 'arithmetic overflow ... result is null')."""
    if tip in ("Integer", "Decimal"):
        return z3.And(v >= _sabit(tip, MIN_DEGER[tip]), v <= _sabit(tip, MAX_DEGER[tip]))
    return T


class Cevirici:
    """Bir ELM kütüphanesini Z3 terimlerine çevirir.

    elm_dizini: <Ad>.json dosyalarının bulunduğu dizin (cql_arac.mjs cevir çıktısı).
    soyut: referansları serbest değişkene dönüşen kütüphane adları (gerçek adlar, takma adlar değil).
    ek: aynı mantığın ikinci kopyası için değişken adı eki (ilişkisel özellikler: monotonluk vb.).
    k: sembolik listelerin en çok eleman sayısı (T3; küçük kapsam varsayımı).
    degerkumeleri: {değer kümesi url'si: [(sistem, kod), ...]} sabit genişletmeler (T2).
    zaman_araligi: serbest Date/DateTime değişkenleri (Now dahil) için veri alanı varsayımı, (ilk, son) datetime.date
        çifti. Verilmezse CQL değer aralığı (0001-01-01 .. 9999-12-31). Kanıtlar bu varsayım altında geçerlidir; tarih
        aritmetiğinin aralık dışı hatası (CQL aralığına göre) ayrıca modellenir.
    """

    def __init__(self, elm_dizini, kutuphane: str, soyut=("Girdi", "Data"), ek: str = "", ortak=(),
                 uyum: str = "spec", k: int = 3, degerkumeleri: dict | None = None,
                 bilinmeyen_degerkumesi: str = "hata", zaman_araligi: tuple | None = None):
        if uyum not in UYUM_KIPLERI:
            raise ValueError(uyum)
        if bilinmeyen_degerkumesi not in ("hata", "uf"):
            raise ValueError(bilinmeyen_degerkumesi)
        # Genişletmesi verilmemiş değer kümesi: "hata" -> AltKumeDisi; "uf" -> yorumlanmamış üyelik yüklemi
        # (aşırı yaklaşıklama: kanıt sağlam kalır, karşı örnek sahte olabilir).
        self.bilinmeyen_degerkumesi = bilinmeyen_degerkumesi
        if zaman_araligi is not None and not zaman_araligi[0] <= zaman_araligi[1]:
            raise ValueError(f"zaman_araligi: {zaman_araligi}")
        self.zaman_araligi = zaman_araligi
        self.uyum = uyum
        self.dizin = Path(elm_dizini)
        self.soyut = set(soyut)
        self.ek = ek
        self.ortak = set(ortak)  # kopyalar arasında paylaşılan serbest değişkenler (ör. param.Simdi)
        self.k = k
        self.degerkumeleri = {u: [tuple(x) for x in kodlar] for u, kodlar in (degerkumeleri or {}).items()}
        self.serbest: dict[str, D] = {}  # skaler yapraklar (atama ve karşı örnek bunlar üzerinden)
        self.kisitlar: list = []  # ortam kısıtları (ör. liste uzunluğu 0..k); kanıtlarda varsayıma eklenir
        self.uyarilar: list[str] = []
        self._elm: dict[str, dict] = {}
        self._bellek: dict[tuple, D] = {}
        self._yapi_bellek: dict[str, D] = {}
        self._uf: dict[tuple, z3.FuncDeclRef] = {}  # yorumlanmamış dize fonksiyonları (adı deterministik)
        # Takvim sınırına bağlı DateTime işlemi ile sıfır olmayan ofsetli DateTime literali bir arada olamaz (V2).
        self._dilim_bagimli = False
        self._ofsetli_literal = False
        # Çalışma zamanı hata koşulları (ör. geçersiz aralık). Her tanım için tanımın köküne göre
        # yol koşuluyla korunmuş (koşul, açıklama) listesi tutulur; referans yerinde o yerin yol
        # koşuluyla tekrar korunur. If/Case dalları tembel, diğer işlenenler istekli varsayılır.
        self._hatalar: dict[tuple, list] = {}
        self._hata_yigini: list[list] = [[]]
        self._yol: list = []
        self.kok = kutuphane
        self._yukle(kutuphane)

    # ---- kütüphane yükleme ----
    def _yukle(self, ad):
        if ad not in self._elm:
            p = self.dizin / f"{ad}.json"
            self._elm[ad] = json.loads(p.read_text(encoding="utf-8"))["library"]
        return self._elm[ad]

    def _takma_ad_coz(self, lib, takma):
        for inc in (lib.get("includes") or {}).get("def", []):
            if inc.get("localIdentifier") == takma:
                # Ad alanlı kütüphanede path "<ad alanı URI>/<ad>" biçimindedir; kütüphane adla yüklenir.
                return inc["path"].rsplit("/", 1)[-1]
        raise AltKumeDisi(f"include bulunamadı: {takma}")

    def _hedef_kutuphane(self, n, lib):
        return self._takma_ad_coz(self._yukle(lib), n["libraryName"]) if n.get("libraryName") else lib

    def _tanim_dugumu(self, lib, ad):
        for s in (lib.get("statements") or {}).get("def", []):
            if s["name"] == ad and s.get("type", "ExpressionDef") != "FunctionDef":
                return s
        raise AltKumeDisi(f"tanım bulunamadı: {ad}")

    def _fonksiyon_dugumu(self, lib, ad, n_arg, imza=None):
        """Çağrılan fonksiyon tanımı. Aynı ad ve argüman sayısında birden fazla tanım (aşırı yükleme) varsa
        çağrının ELM imzası (FunctionRef.signature) tanımların işlenen tipleriyle birebir eşlenir; imza yoksa ya
        da tek bir tanımla eşleşmiyorsa tanım seçilmez (ilk adayı almak yanlış gövdeye bağlayabilir)."""
        adaylar = [s for s in (lib.get("statements") or {}).get("def", [])
                   if s["name"] == ad and s.get("type") == "FunctionDef" and len(s.get("operand", [])) == n_arg]
        if not adaylar:
            raise AltKumeDisi(f"fonksiyon bulunamadı: {ad}/{n_arg}")
        if len(adaylar) == 1:
            return adaylar[0]
        if isinstance(imza, dict):
            imza = [imza]
        if imza and len(imza) == n_arg:
            hedef = tuple(_tip_anahtari(t) for t in imza)
            uyan = [s for s in adaylar if tuple(_islenen_tip_anahtari(o) for o in s["operand"]) == hedef]
            if len(uyan) == 1:
                return uyan[0]
        raise AltKumeDisi(f"aşırı yüklenmiş fonksiyon imzayla çözülemedi: {ad}/{n_arg}")

    def _bildirim(self, lib, bolum, ad):
        for x in (self._yukle(lib).get(bolum) or {}).get("def", []):
            if x["name"] == ad:
                return x
        raise AltKumeDisi(f"{bolum} içinde bulunamadı: {ad}")

    # ---- serbest değişkenler ----
    def _serbest_skaler(self, anahtar: str, tip: str, null_olabilir=True) -> D:
        ad = anahtar if anahtar in self.ortak else anahtar + self.ek
        if ad in self.serbest:
            return self.serbest[ad]
        s = _sort(tip)
        if s is None or tip == "Quantity":
            raise AltKumeDisi(f"serbest değişken tipi desteklenmiyor: {anahtar}: {tip}")
        nul = z3.Bool(f"{ad}__null") if null_olabilir else F
        d = D(tip, nul, z3.Const(f"{ad}__v", s))
        if tip in ("Date", "DateTime"):
            # Gerçek değerler CQL aralığındadır (0001-01-01 .. 9999-12-31); veri alanı varsayımı verildiyse onun içinde.
            lo, hi = self._zaman_siniri(tip)
            self.kisitlar.append(z3.And(d.v >= _sabit(tip, lo), d.v <= _sabit(tip, hi)))
        self.serbest[ad] = d
        return d

    def _zaman_siniri(self, tip: str) -> tuple[int, int]:
        """Serbest Date (gün sayısı) ya da DateTime (UTC ms) değişkeninin alt ve üst sınırı."""
        if self.zaman_araligi is None:
            return MIN_DEGER[tip], MAX_DEGER[tip]
        ga, gb = (x.toordinal() - _EPOCH_GUN for x in self.zaman_araligi)
        if tip == "Date":
            return max(ga, MIN_DEGER["Date"]), min(gb, MAX_DEGER["Date"])
        return max(ga * GUN_MS, MIN_DEGER["DateTime"]), min((gb + 1) * GUN_MS - 1, MAX_DEGER["DateTime"])

    def serbest_degisken(self, anahtar: str, tip: str) -> D:
        return self.serbest_yapi(anahtar, tip)

    def serbest_yapi(self, anahtar: str, yapi, null_olabilir: bool = False) -> D:
        """Soyutlanan değer için serbest değer (veri erişimi).

        Skaler: nullable serbest değişken. Liste: uzunluk değişkeni (<ad>#n, 0..k) ve k eleman; listenin
        kendisi null değildir (Retrieve semantiği). Demet: alanlar ayrı ayrı nullable; demetin kendisi
        null değildir. Code: sistem (<ad>.system, null değil) ve kod (<ad>.code, nullable).
        FHIR sınıfı: alanları istendikçe açılan demet; alan değerleri <ad>.<alan> anahtarlı ve
        nullable, alan demetlerinin varlığı <ad>.<alan>#var. Liste alanında <ad>.<alan>#n = 0, alanın
        bulunmaması ve değerin null olması demektir (boş FHIR dizisi yoktur).
        Seçim tipi: seçici <ad>#tip (0..seçenek sayısı-1), seçenekler <ad>:<kısa tip adı>.
        """
        if isinstance(yapi, str):
            if yapi == "Any":
                # Tipi bilinmeyen değer (ör. farklı kaynak tiplerinin birleşimi List<Any>): yalnız null bayrağı
                # modellenir (<ad>#var); içeriğe dokunan her işlem AltKumeDisi verir.
                if anahtar not in self._yapi_bellek:
                    var = self._serbest_skaler(anahtar + "#var", "Boolean", null_olabilir=False)
                    self._yapi_bellek[anahtar] = D("Opak", z3.Not(var.v), None)
                return self._yapi_bellek[anahtar]
            if yapi == "Code":
                if anahtar not in self._yapi_bellek:
                    sistem = self._serbest_skaler(anahtar + ".system", "String", null_olabilir=False)
                    kod = self._serbest_skaler(anahtar + ".code", "String")
                    self._yapi_bellek[anahtar] = D("Code", kod.nul, (sistem.v, kod.v))
                return self._yapi_bellek[anahtar]
            return self._serbest_skaler(anahtar, yapi)
        if yapi is None:
            raise AltKumeDisi(f"serbest değişken tipi bilinmiyor: {anahtar}")
        if anahtar in self._yapi_bellek:
            return self._yapi_bellek[anahtar]
        tur = yapi[0]
        if tur == "List":
            n = self._serbest_skaler(anahtar + "#n", "Integer", null_olabilir=False)
            self.kisitlar.append(z3.And(n.v >= 0, n.v <= self.k))
            # FHIR liste alanında elemanlar null olmaz (JSON dizisinde null eleman temsil edilemez).
            el = [(n.v > i, self._fhir_ic(f"{anahtar}[{i}]", yapi[1]) if null_olabilir
                   else self.serbest_yapi(f"{anahtar}[{i}]", yapi[1])) for i in range(self.k)]
            # FHIR liste alanı: bulunmayan alan null'dur (cql-exec-fhir 2.2.0 ve cqf motorunun FHIR model
            # çözücüsü; FHIR JSON boş dizi yazmaz). Retrieve sonucu ise null değildir.
            d = D("List", (n.v == 0) if null_olabilir else F, el, nokta=_yapi_adi(yapi[1]))
        elif tur == "Tuple" and isinstance(yapi[1], FhirSinif):
            nul = F
            if null_olabilir:
                nul = z3.Not(self._serbest_skaler(anahtar + "#var", "Boolean", null_olabilir=False).v)
            d = D("Tuple", nul, TembelDemet(
                yapi[1].ad, lambda k, y, a=anahtar: self.serbest_yapi(f"{a}.{k}", y, null_olabilir=True)))
        elif tur == "Choice":
            secenekler = yapi[1]
            if not secenekler or any(a is None or y is None for a, y in secenekler):
                raise AltKumeDisi(f"seçim tipi: {anahtar}")
            sec = self._serbest_skaler(anahtar + "#tip", "Integer", null_olabilir=False)
            self.kisitlar.append(z3.And(sec.v >= 0, sec.v < len(secenekler)))
            nul = F
            if null_olabilir:
                nul = z3.Not(self._serbest_skaler(anahtar + "#var", "Boolean", null_olabilir=False).v)
            # Seçilen seçenek null olmaz: seçim alanının yokluğunu <ad>#var taşır.
            d = D("Choice", nul, SecimDeger(sec.v, secenekler, lambda i, a=anahtar: self._fhir_ic(
                f"{a}:{secenekler[i][0].split('.', 1)[-1]}", secenekler[i][1])))
        elif tur == "Tuple":
            d = D("Tuple", F, {ad: self.serbest_yapi(f"{anahtar}.{ad}", y) for ad, y in yapi[1]})
        else:
            raise AltKumeDisi(f"serbest değişken tipi desteklenmiyor: {anahtar}: {tur}")
        self._yapi_bellek[anahtar] = d
        return d

    def _fhir_ic(self, anahtar: str, yapi) -> D:
        """FHIR liste elemanı ya da seçim seçeneği: null olmayan değer (skaler ya da sınıf)."""
        if isinstance(yapi, str) and yapi not in ("Any", "Code"):
            return self._serbest_skaler(anahtar, yapi, null_olabilir=False)
        if isinstance(yapi, str):
            raise AltKumeDisi(f"FHIR iç değer tipi: {anahtar}: {yapi}")
        return self.serbest_yapi(anahtar, yapi)

    def serbest_degisken_ad(self, anahtar: str) -> D:
        """Önceden oluşmuş serbest değişkeni anahtarla bul (ör. "Girdi.X", "param.Simdi")."""
        for ad in (anahtar + self.ek, anahtar):
            if ad in self.serbest:
                return self.serbest[ad]
        raise KeyError(f"serbest değişken yok (önce ilgili tanımı çevirin): {anahtar}")

    # ---- genel giriş ----
    def tanim(self, ad: str, kutuphane: str | None = None) -> D:
        kutuphane = kutuphane or self.kok
        anahtar = ("def", kutuphane, ad)
        if anahtar not in self._bellek:
            lib = self._yukle(kutuphane)
            dugum = self._tanim_dugumu(lib, ad)
            self._hata_yigini.append([])
            eski_yol, self._yol = self._yol, []
            try:
                self._bellek[anahtar] = self._tanim_cevir(kutuphane, ad, dugum)
            finally:
                self._hatalar[anahtar] = self._hata_yigini.pop()
                self._yol = eski_yol
        for kosul, aciklama in self._hatalar[anahtar]:
            self._hata_yigini[-1].append((z3.And(self._yol_kosulu(), kosul), aciklama))
        return self._bellek[anahtar]

    def _tanim_cevir(self, kutuphane, ad, dugum):
        ifade = dugum.get("expression")
        if _veri_erisimi_var(ifade, ("Retrieve",)):
            return self._soyutla(kutuphane, ad, dugum, "veri erişimi (Retrieve)")
        try:
            return self.ifade(ifade, kutuphane, {})
        except AltKumeDisi as e:
            # Çevrilemeyen sorgu içeren tanım soyutlanır (aşırı yaklaşıklama: kanıt sağlam kalır,
            # karşı örnek sahte olabilir). Sorgusuz tanımlarda hata yukarı iletilir.
            if not _veri_erisimi_var(ifade, ("Query",)):
                raise
            self._hata_yigini[-1].clear()
            return self._soyutla(kutuphane, ad, dugum, f"sorgu çevrilemedi ({e})")

    def _soyutla(self, kutuphane, ad, dugum, neden):
        yapi = dugum_tip_yapisi(dugum) or dugum_tip_yapisi(dugum.get("expression", {}))
        self.uyarilar.append(f"{kutuphane}.{ad}: {neden}; serbest değişkenle soyutlandı")
        return self.serbest_yapi(f"{kutuphane}.{ad}", yapi)

    def hata_kosulu(self, ad: str, kutuphane: str | None = None):
        """Tanımın değerlendirilmesinin çalışma zamanı hatasıyla bitme koşulu (Bool terim)."""
        self.tanim(ad, kutuphane)
        hs = self._hatalar[("def", kutuphane or self.kok, ad)]
        return z3.Or([k for k, _ in hs]) if hs else F

    def hata_listesi(self, ad: str, kutuphane: str | None = None):
        self.tanim(ad, kutuphane)
        return list(self._hatalar[("def", kutuphane or self.kok, ad)])

    def _yol_kosulu(self):
        return z3.And(self._yol) if self._yol else T

    def _hata_ekle(self, kosul, aciklama):
        self._hata_yigini[-1].append((z3.And(self._yol_kosulu(), kosul), aciklama))

    def tanimlar(self, kutuphane: str | None = None) -> list[str]:
        lib = self._yukle(kutuphane or self.kok)
        return [s["name"] for s in lib["statements"]["def"] if s.get("type", "ExpressionDef") != "FunctionDef"]

    # ---- ifade çevirisi ----
    def ifade(self, n: dict, lib: str, kapsam: dict) -> D:
        t = n.get("type")
        f = getattr(self, f"_e_{t}", None)
        if f is None:
            raise AltKumeDisi(f"desteklenmeyen düğüm: {t} (konum {n.get('locator')})")
        return f(n, lib, kapsam)

    def _ops(self, n, lib, kapsam):
        o = n.get("operand")
        if isinstance(o, dict):
            o = [o]
        return [self.ifade(x, lib, kapsam) for x in o]

    def _tek(self, n, lib, kapsam, alan="operand"):
        o = n[alan]
        return self.ifade(o[0] if isinstance(o, list) else o, lib, kapsam)

    def _dalda(self, kosul, dugum, lib, kapsam):
        self._yol.append(kosul)
        try:
            return self.ifade(dugum, lib, kapsam)
        finally:
            self._yol.pop()

    def _sabit_deger(self, dugum, lib, kapsam):
        """Sabite indirgenen ifadenin Python değeri (int | Fraction | None)."""
        x = self.ifade(dugum, lib, kapsam)
        nul, v = z3.simplify(x.nul), z3.simplify(x.v)
        if z3.is_true(nul):
            return None
        if not z3.is_false(nul):
            raise AltKumeDisi("sabit beklenen yerde değişken ifade")
        if z3.is_int_value(v):
            return v.as_long()
        if z3.is_rational_value(v):
            return Fraction(v.numerator_as_long(), v.denominator_as_long())
        raise AltKumeDisi("sabit beklenen yerde değişken ifade")

    # ---- referanslar ----
    def _e_ExpressionRef(self, n, lib, kapsam):
        if n.get("libraryName"):
            hedef = self._takma_ad_coz(self._yukle(lib), n["libraryName"])
            if hedef in self.soyut:
                return self.serbest_yapi(f"{hedef}.{n['name']}", dugum_tip_yapisi(n))
            return self.tanim(n["name"], hedef)
        return self.tanim(n["name"], lib)

    def _e_ParameterRef(self, n, lib, kapsam):
        if n.get("libraryName"):
            raise AltKumeDisi("başka kütüphanenin parametresi")
        yapi = dugum_tip_yapisi(n)
        if yapi is None:
            p = self._bildirim(lib, "parameters", n["name"])
            yapi = tip_yapisi(p.get("parameterTypeSpecifier"))
        return self.serbest_yapi(f"param.{n['name']}", yapi)

    def _e_OperandRef(self, n, lib, kapsam):
        return kapsam[n["name"]]

    def _e_AliasRef(self, n, lib, kapsam):
        if n["name"] not in kapsam:
            raise AltKumeDisi(f"takma ad bulunamadı: {n['name']}")
        return kapsam[n["name"]]

    def _e_FunctionRef(self, n, lib, kapsam):
        args = self._ops(n, lib, kapsam)
        hedef = lib
        if n.get("libraryName"):
            hedef = self._takma_ad_coz(self._yukle(lib), n["libraryName"])
            if hedef == "FHIRHelpers":
                if len(args) != 1:
                    raise AltKumeDisi("FHIRHelpers çağrısı")
                a = args[0]
                if n["name"] == "ToCode" and isinstance(a.v, TembelDemet) and a.v.sinif == "FHIR.Coding":
                    return _kodlamadan_kod(a)
                beklenen = _FHIRHELPERS_OZDES.get(n["name"])
                if beklenen:
                    # FHIR ilkel -> System eşlemesi altında özdeşlik; tip tutmazsa sessiz yaklaşıklama yok.
                    if a.tip == "Any":
                        return null_deger(beklenen)
                    if a.tip != beklenen:
                        raise AltKumeDisi(f"FHIRHelpers.{n['name']}: {a.tip}")
                    return a
                if isinstance(a.v, (TembelDemet, SecimDeger)):
                    raise AltKumeDisi(f"FHIRHelpers.{n['name']}")
                return a  # System tipli soyut veri arayüzünde özdeşlik
        fd = self._fonksiyon_dugumu(self._yukle(hedef), n["name"], len(args), n.get("signature"))
        if fd.get("external"):
            raise AltKumeDisi(f"harici fonksiyon: {n['name']}")
        yeni = {op["name"]: a for op, a in zip(fd["operand"], args)}
        return self.ifade(fd["expression"], hedef, yeni)

    def _e_Now(self, n, lib, kapsam):
        # Değerlendirme zamanı: bir değerlendirme boyunca sabit, null olmayan serbest DateTime (kopyalarda ortak).
        self.ortak.add("sistem.Now")
        return self._serbest_skaler("sistem.Now", "DateTime", null_olabilir=False)

    def _bugun(self):
        return D("Date", F, _floor_div(self._e_Now(None, None, None).v, GUN_MS))

    def _e_Today(self, n, lib, kapsam):
        # Değerlendirme zamanının tarihi; değerlendirme saat dilimi UTC varsayılır (V2).
        return self._bugun()

    def _takvim_dilimi(self):
        """Gün ve üstü takvim sınırına bağlı DateTime işlemi (DateFrom, gün/ay/yıl hassasiyeti, gün farkı...).
        DateTime UTC ms olarak tutulduğundan doğruluk bütün değerlerin UTC olmasına bağlıdır (V2). Sıfır olmayan
        ofsetli literal aynı çeviride görülürse sessiz yaklaşıklama yapılmaz."""
        self._dilim_bagimli = True
        if self._ofsetli_literal:
            raise AltKumeDisi("sıfır olmayan saat dilimi ofsetli DateTime ile takvim sınırına bağlı işlem (V2)")

    # ---- literaller ----
    def _e_Literal(self, n, lib, kapsam):
        vt = n["valueType"].split("}")[-1]
        val = n.get("value")
        if vt == "Boolean":
            return D("Boolean", F, z3.BoolVal(str(val).lower() == "true"))
        if vt == "Integer":
            v = int(val)
            if not MIN_DEGER["Integer"] <= v <= MAX_DEGER["Integer"]:
                self._hata_ekle(T, f"Integer literal aralık dışı: {val}")
            return D("Integer", F, z3.IntVal(v))
        if vt == "Decimal":
            s = str(val).lstrip("+-")
            f = Fraction(str(val))
            if (len(s.split(".")[1]) if "." in s else 0) > 8 or not MIN_DEGER["Decimal"] <= f <= MAX_DEGER["Decimal"]:
                self._hata_ekle(T, f"Decimal literal hassasiyet/aralık dışı: {val}")
            return D("Decimal", F, z3.RealVal(str(f)))
        if vt == "String":
            return D("String", F, dize_val(str(val)))
        raise AltKumeDisi(f"literal tipi: {vt}")

    def _e_Null(self, n, lib, kapsam):
        y = dugum_tip_yapisi(n)
        if isinstance(y, tuple) and (y[0] == "Choice" or (y[0] == "Tuple" and isinstance(y[1], FhirSinif))):
            return _null_yapi(y)
        nokta = _yapi_adi(y[1]) if isinstance(y, tuple) and y[0] in ("List", "Interval") else None
        return null_deger(_yapi_adi(y) or "Any", nokta)

    @staticmethod
    def _hedef_tip_adi(n, alan):
        """As/Is hedefinin tam adı ('FHIR.Quantity', 'System.String') ya da None."""
        ts = n.get(f"{alan}TypeSpecifier")
        if ts:
            return _ham_ad(ts["name"]) if ts.get("type") == "NamedTypeSpecifier" else None
        return _ham_ad(n[f"{alan}Type"]) if n.get(f"{alan}Type") else None

    @staticmethod
    def _tip_iliskisi(kaynak: str | None, hedef: str | None, islem: str) -> bool:
        """Statik tipi `kaynak` olan bir değer `hedef` tipinde midir? Aynı tip, `System.Any` ya da kaynağın üst
        sınıfı -> evet; ilişkisiz tipler -> hayır (değer hiçbir zaman hedef tipte olamaz). Hedef kaynağın alt
        sınıfıysa sonuç değerin çalışma zamanı tipine bağlıdır; FHIR ile System tipleri arasında ise çalışma zamanı
        gösterimi motora bağlıdır. İkisi de modellenmez (alt küme dışı)."""
        if kaynak is None or hedef is None:
            raise AltKumeDisi(f"{islem}: adsız tip")
        if kaynak == hedef or hedef == "System.Any":
            return True
        kf, hf = kaynak.startswith("FHIR."), hedef.startswith("FHIR.")
        if kf != hf:
            raise AltKumeDisi(f"{islem}: FHIR ve System tipleri arasında: {kaynak} / {hedef}")
        if not kf:
            return False  # System tipleri arasında (Any dışında) alt tip ilişkisi yok; örtük dönüşüm ELM'de açıktır
        mi = _mi()
        if mi.turetilmis_mi(kaynak, hedef):
            return True
        if mi.turetilmis_mi(hedef, kaynak):
            raise AltKumeDisi(f"{islem}: hedef kaynağın alt sınıfı (çalışma zamanı tipine bağlı): {hedef} < {kaynak}")
        return False

    def _secim_eslesen(self, x: "D", ad: str | None, islem: str) -> list[int]:
        """Seçim değerinde `is`/`as` hedefiyle eşleşen seçenek indeksleri; hiçbiri eşleşmiyorsa boş liste
        (`is` yanlış, `as` null). Seçim tipli parametreye daha dar seçim tipli argüman verilen fonksiyon satır içine
        alınınca, parametrenin seçeneklerinden bazıları argümanda bulunmaz."""
        return [i for i, (a, _) in enumerate(x.v.secenekler) if self._tip_iliskisi(a, ad, islem)]

    def _secenek_karsiligi(self, kaynak: str | None, hedefler, islem: str):
        """Statik tipi `kaynak` olan değerin hedef seçim tipindeki seçeneği (indeks) ya da None (hiçbiri)."""
        js = [j for j, (a, _) in enumerate(hedefler) if self._tip_iliskisi(kaynak, a, islem)]
        if len(js) > 1:
            js = [j for j in js if hedefler[j][0] == kaynak]
            if len(js) != 1:
                raise AltKumeDisi(f"{islem}: değer birden fazla seçeneğe uyuyor: {kaynak}")
        return js[0] if js else None

    @staticmethod
    def _statik_tip_adi(dugum: dict, x: "D") -> str | None:
        """İşlenenin statik tipinin tam adı (ELM sonuç tipinden; yoksa FHIR sınıf değerinin sınıfı)."""
        rt = dugum.get("resultTypeName")
        if not rt and (dugum.get("resultTypeSpecifier") or {}).get("type") == "NamedTypeSpecifier":
            rt = dugum["resultTypeSpecifier"]["name"]
        if rt:
            return _ham_ad(rt)
        if isinstance(x.v, TembelDemet):
            return x.v.sinif
        return None

    def _secime_donustur(self, n, x: "D", y) -> "D":
        """`As` ile seçim tipine dönüşüm: CQL çeviricisi bunu farklı tipli `case`/`if` dallarını ve seçim tipli
        parametreye verilen argümanı ortak tipe getirmek için ekler. Sonucun seçeneği değerin tipinden belirlenir;
        değer hedef seçeneklerin hiçbirinde olamıyorsa sonuç null'dur."""
        hedefler = y[1]
        if any(a is None for a, _ in hedefler):
            raise AltKumeDisi("As: adsız seçenekli seçim tipi")
        if x.tip == "Any":
            if z3.is_true(z3.simplify(x.nul)):
                return _null_yapi(y)
            raise AltKumeDisi("As: tipi bilinmeyen değerden seçim tipine")
        if x.tip != "Choice":
            j = self._secenek_karsiligi(self._statik_tip_adi(n["operand"], x), hedefler, "As")
            if j is None:
                return _null_yapi(y)
            return D("Choice", x.nul, SecimDeger(z3.IntVal(j), hedefler,
                                                 lambda k: x if k == j else _null_yapi(hedefler[k][1])))
        esle = {}  # kaynak seçenek -> hedef seçenek
        for i, (a, _) in enumerate(x.v.secenekler):
            j = self._secenek_karsiligi(a, hedefler, "As")
            if j is not None:
                esle[i] = j
        if len(set(esle.values())) != len(esle):
            raise AltKumeDisi("As: birden fazla kaynak seçeneği aynı hedef seçeneğe düşüyor")
        if not esle:
            return _null_yapi(y)
        secim = z3.IntVal(0)
        for i, j in esle.items():
            secim = z3.If(x.v.secim == i, z3.IntVal(j), secim)
        nul = z3.Or(x.nul, z3.Not(z3.Or([x.v.secim == i for i in esle])))
        geri = {j: i for i, j in esle.items()}
        kv = x.v
        return D("Choice", nul, SecimDeger(secim, hedefler,
                                           lambda k: kv.alt(geri[k]) if k in geri else _null_yapi(hedefler[k][1])))

    def _as_hedef_yapisi(self, n):
        y = tip_yapisi(n.get("asTypeSpecifier")) if n.get("asTypeSpecifier") else None
        if y is None:
            ham = n.get("asType") or ""
            y = (fhir_yapi(_ham_ad(ham)) if ham.startswith(FHIR_NS) else ham.split("}")[-1]) or dugum_tip_yapisi(n)
        hedef = _yapi_adi(y)
        nokta = _yapi_adi(y[1]) if isinstance(y, tuple) and y[0] in ("List", "Interval") else None
        return y, hedef, nokta

    def _e_As(self, n, lib, kapsam):
        x = self.ifade(n["operand"], lib, kapsam)
        y, hedef, nokta = self._as_hedef_yapisi(n)
        if isinstance(y, tuple) and y[0] == "Choice":
            if n.get("strict"):
                raise AltKumeDisi("As (strict): seçim tipine")
            return self._secime_donustur(n, x, y)
        if x.tip == "Choice":
            if n.get("strict"):
                raise AltKumeDisi("As (strict): seçim tipi")
            ad = self._hedef_tip_adi(n, "as")
            eslesen = self._secim_eslesen(x, ad, "As")
            if not eslesen:
                return _null_yapi(y) if isinstance(y, tuple) else null_deger(hedef, nokta)
            if len(eslesen) > 1:
                raise AltKumeDisi(f"As: birden fazla seçenek hedefe uyuyor: {ad}")
            i = eslesen[0]
            return _null_yay(x.v.alt(i), z3.Or(x.nul, x.v.secim != i))
        if x.tip == "Any":
            if z3.is_true(x.nul):
                return _null_yapi(y) if isinstance(y, tuple) else null_deger(hedef, nokta)
            return D(hedef, x.nul, x.v)
        if hedef and x.tip != hedef:
            raise AltKumeDisi(f"As dönüşümü: {x.tip} -> {hedef}")
        if isinstance(x.v, TembelDemet):
            # Yalnız aynı sınıfa ya da üst sınıfa dönüşüm; alt sınıfa dönüşüm çalışma zamanı tipi ister.
            if not (isinstance(y, tuple) and isinstance(y[1], FhirSinif) and _mi().turetilmis_mi(x.v.sinif, y[1].ad)):
                raise AltKumeDisi(f"As: FHIR {x.v.sinif} -> {y}")
        return x

    def _e_Is(self, n, lib, kapsam):
        x = self.ifade(n["operand"], lib, kapsam)
        if x.tip != "Choice":
            raise AltKumeDisi("Is: yalnız FHIR seçim tipleri")
        eslesen = self._secim_eslesen(x, self._hedef_tip_adi(n, "is"), "Is")
        return D("Boolean", F, z3.And(z3.Not(x.nul), z3.Or([x.v.secim == i for i in eslesen] or [F])))

    def _e_ToDecimal(self, n, lib, kapsam):
        (x,) = self._ops(n, lib, kapsam)
        if x.tip == "Decimal":
            return x
        if x.tip == "Any":
            return null_deger("Decimal")
        if x.tip != "Integer":
            raise AltKumeDisi(f"ToDecimal: {x.tip}")
        return D("Decimal", x.nul, z3.ToReal(x.v))

    def _e_Quantity(self, n, lib, kapsam):
        return D("Quantity", F, z3.RealVal(str(Fraction(str(n["value"])))), birim=n.get("unit", "1"))

    def _e_MinValue(self, n, lib, kapsam):
        tip = n["valueType"].split("}")[-1]
        if tip not in MIN_DEGER:
            raise AltKumeDisi(f"MinValue: {tip}")
        return D(tip, F, _sabit(tip, MIN_DEGER[tip]))

    def _e_MaxValue(self, n, lib, kapsam):
        tip = n["valueType"].split("}")[-1]
        if tip not in MAX_DEGER:
            raise AltKumeDisi(f"MaxValue: {tip}")
        return D(tip, F, _sabit(tip, MAX_DEGER[tip]))

    def _e_DateTime(self, n, lib, kapsam):
        degerler = []
        for p in ["year", "month", "day", "hour", "minute", "second", "millisecond"]:
            c = n.get(p)
            if c is None:
                raise AltKumeDisi("kısmi hassasiyetli DateTime")
            v = self._sabit_deger(c, lib, kapsam)
            if not isinstance(v, int):
                raise AltKumeDisi("DateTime bileşeni sabit tamsayı değil")
            degerler.append(v)
        y, mo, d, h, mi, s, ms = degerler
        try:
            t = _dt.datetime(y, mo, d, h, mi, s, ms * 1000)
        except (ValueError, OverflowError):
            self._hata_ekle(T, f"geçersiz DateTime {degerler} (konum {n.get('locator')})")
            return D("DateTime", F, z3.IntVal(0))
        # Değer UTC ms'dir: ofset (saat, Decimal) çıkarılır. Ofsetsiz değer değerlendirme saat dilimindedir;
        # bu dilim UTC varsayılır (V2: tek saat dilimi varsayımı).
        tz = n.get("timezoneOffset")
        if tz is None:
            self.uyarilar.append("saat dilimi verilmemiş DateTime: değerlendirme saat dilimi UTC varsayıldı (V2)")
            ofset = 0
        else:
            ofset = self._sabit_deger(tz, lib, kapsam)
            if ofset is None:
                raise AltKumeDisi("null saat dilimi ofseti")
        if ofset != 0:
            self._ofsetli_literal = True
            if self._dilim_bagimli:
                raise AltKumeDisi("sıfır olmayan saat dilimi ofsetli DateTime ile takvim sınırına bağlı işlem (V2)")
        return D("DateTime", F, z3.IntVal(int((t - EPOCH) / _dt.timedelta(milliseconds=1)) - int(Fraction(ofset) * 3_600_000)))

    def _e_Date(self, n, lib, kapsam):
        degerler = []
        for p in ("year", "month", "day"):
            c = n.get(p)
            if c is None:
                raise AltKumeDisi("kısmi hassasiyetli Date")
            v = self._sabit_deger(c, lib, kapsam)
            if not isinstance(v, int):
                raise AltKumeDisi("Date bileşeni sabit tamsayı değil")
            degerler.append(v)
        try:
            g = _dt.date(*degerler).toordinal() - _EPOCH_GUN
        except (ValueError, OverflowError):
            self._hata_ekle(T, f"geçersiz Date {degerler} (konum {n.get('locator')})")
            return D("Date", F, z3.IntVal(0))
        return D("Date", F, z3.IntVal(g))

    def _tarihe(self, x, baglam):
        """DateTime -> Date (değerin kendi ofsetindeki tarih; V2 altında UTC)."""
        if x.tip == "Any":
            return null_deger("Date")
        if x.tip == "Date":
            return x
        if x.tip != "DateTime":
            raise AltKumeDisi(f"{baglam}: {x.tip}")
        self._takvim_dilimi()
        return D("Date", x.nul, _floor_div(x.v, GUN_MS))

    def _e_DateFrom(self, n, lib, kapsam):
        (x,) = self._ops(n, lib, kapsam)
        return self._tarihe(x, "DateFrom")

    def _e_ToDate(self, n, lib, kapsam):
        (x,) = self._ops(n, lib, kapsam)
        return self._tarihe(x, "ToDate")

    def _e_ToDateTime(self, n, lib, kapsam):
        (x,) = self._ops(n, lib, kapsam)
        if x.tip == "Any":
            return null_deger("DateTime")
        if x.tip == "DateTime":
            return x
        if x.tip == "Date":
            # Sonuç saat bileşenleri belirtilmemiş (kısmi hassasiyetli) DateTime'dır; işlemleri belirsizlik doğurur.
            raise AltKumeDisi("ToDateTime(Date): kısmi hassasiyetli DateTime (belirsizlik)")
        raise AltKumeDisi(f"ToDateTime: {x.tip}")

    def _e_Interval(self, n, lib, kapsam):
        if "lowClosedExpression" in n or "highClosedExpression" in n:
            raise AltKumeDisi("dinamik aralık kapalılığı")
        lo = self.ifade(n["low"], lib, kapsam)
        hi = self.ifade(n["high"], lib, kapsam)
        nokta = lo.tip if lo.tip != "Any" else hi.tip
        if nokta == "Any":
            y = dugum_tip_yapisi(n)
            nokta = _yapi_adi(y[1]) if isinstance(y, tuple) else "Any"
        if lo.tip == "Any":
            lo = null_deger(nokta)
        if hi.tip == "Any":
            hi = null_deger(nokta)
        _skaler(lo, "Interval sınırı")
        _skaler(hi, "Interval sınırı")
        lc, hc = bool(n.get("lowClosed", True)), bool(n.get("highClosed", True))
        # Geçersiz aralık (başlangıç > bitiş) çalışma zamanı hatasıdır; açık sınırda ardıl/öncül alınır.
        if nokta in ADIM:
            bas, bit = _bas(lo, lc, nokta), _bit(hi, hc, nokta)
            self._hata_ekle(z3.And(z3.Not(lo.nul), z3.Not(hi.nul), bas > bit),
                            f"geçersiz aralık (konum {n.get('locator')})")
        nul = z3.And(lo.nul, hi.nul) if self.uyum == "cqf-js" else F
        return D("Interval", nul, (lo, hi, lc, hc), nokta=nokta)

    def _e_List(self, n, lib, kapsam):
        el = [self.ifade(x, lib, kapsam) for x in n.get("element", [])]
        nokta = next((e.tip for e in el if e.tip != "Any"), None)
        if nokta is None:
            y = dugum_tip_yapisi(n)
            nokta = _yapi_adi(y[1]) if isinstance(y, tuple) and y[0] == "List" else None
        return D("List", F, [(T, e) for e in el], nokta=nokta)

    def _e_Tuple(self, n, lib, kapsam):
        return D("Tuple", F, {e["name"]: self.ifade(e["value"], lib, kapsam) for e in n.get("element", [])})

    def _e_Property(self, n, lib, kapsam):
        if n.get("source") is not None:
            s = self.ifade(n["source"], lib, kapsam)
        elif n.get("scope"):
            if n["scope"] not in kapsam:
                raise AltKumeDisi(f"Property kapsamı bulunamadı: {n['scope']}")
            s = kapsam[n["scope"]]
        else:
            raise AltKumeDisi("Property kaynağı yok")
        for parca in n["path"].split("."):
            if s.tip in ("String", "Boolean", "Integer", "Decimal", "DateTime", "Date") and parca == "value":
                continue  # FHIR ilkel değerinin value alanı: System tipine eşleme altında değerin kendisi
            if s.tip == "Code" and parca in ("code", "system"):
                # System.Code alanları (FHIR Coding sınıftır ve buraya gelmez); display/version modellenmez.
                # ToCode'un null kod/sistem için koyduğu ayrılmış değer burada yeniden null olur.
                deger = s.v[1] if parca == "code" else s.v[0]
                s = D("String", z3.Or(s.nul, deger == dize_val(KOD_YOK)), deger)
                continue
            if s.tip != "Tuple":
                raise AltKumeDisi(f"Property: {s.tip}.{parca} (yalnız demet alanları)")
            alan = s.v.get(parca)
            if alan is None:
                y = dugum_tip_yapisi(n)
                nokta = _yapi_adi(y[1]) if isinstance(y, tuple) and y[0] in ("List", "Interval") else None
                alan = null_deger(_yapi_adi(y) or "Any", nokta)
            s = _null_yay(alan, s.nul)
        return s

    # ---- terminoloji (T2) ----
    def _kod_sistemi_url(self, sistem_ref, lib):
        hedef = self._hedef_kutuphane(sistem_ref, lib)
        return self._bildirim(hedef, "codeSystems", sistem_ref["name"])["id"]

    def _e_CodeSystemRef(self, n, lib, kapsam):
        return D("CodeSystem", F, self._kod_sistemi_url(n, lib))

    def _e_Code(self, n, lib, kapsam):
        return D("Code", F, (dize_val(self._kod_sistemi_url(n["system"], lib)), dize_val(n["code"])))

    def _e_CodeRef(self, n, lib, kapsam):
        hedef = self._hedef_kutuphane(n, lib)
        c = self._bildirim(hedef, "codes", n["name"])
        return D("Code", F, (dize_val(self._kod_sistemi_url(c["codeSystem"], hedef)), dize_val(c["id"])))

    def _e_ValueSetRef(self, n, lib, kapsam):
        hedef = self._hedef_kutuphane(n, lib)
        return D("ValueSet", F, self._bildirim(hedef, "valueSets", n["name"])["id"])

    def _e_InValueSet(self, n, lib, kapsam):
        x = self.ifade(n["code"], lib, kapsam)
        vs_dugum = n.get("valueset") or n.get("valuesetExpression")
        if vs_dugum is None:
            raise AltKumeDisi("InValueSet: değer kümesi yok")
        vs = self._e_ValueSetRef(vs_dugum, lib, kapsam) if "type" not in vs_dugum else self.ifade(vs_dugum, lib, kapsam)
        if vs.tip != "ValueSet":
            raise AltKumeDisi("InValueSet: değer kümesi ifadesi")
        if vs.v not in self.degerkumeleri and self.bilinmeyen_degerkumesi == "hata":
            raise AltKumeDisi(f"değer kümesi genişletmesi verilmedi: {vs.v}")
        if x.tip == "Any":
            return D("Boolean", F, F)  # kod null ise yanlış
        if x.tip != "Code":
            raise AltKumeDisi(f"InValueSet: {x.tip} (yalnız Code)")
        if vs.v not in self.degerkumeleri:
            uye = self._uf_uygula("InValueSet", [dize_val(vs.v), x.v[0], x.v[1]], z3.BoolSort())
            return D("Boolean", F, z3.And(z3.Not(x.nul), uye))
        uyeler = self.degerkumeleri[vs.v]
        uye = z3.Or([z3.And(x.v[0] == dize_val(s), x.v[1] == dize_val(c)) for s, c in uyeler]) if uyeler else F
        return D("Boolean", F, z3.And(z3.Not(x.nul), uye))

    # ---- mantık ----
    def _e_And(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        return kleene_and(a, b)

    def _e_Or(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        return kleene_or(a, b)

    def _e_Not(self, n, lib, kapsam):
        (a,) = self._ops(n, lib, kapsam)
        return kleene_not(a)

    def _e_Implies(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        return kleene_or(kleene_not(a), b)

    def _e_Xor(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        return D("Boolean", z3.Or(a.nul, b.nul), z3.Xor(a.v, b.v))

    @staticmethod
    def _sabit_dize_dugumu(dugum):
        """Sabit dize düğümünün değeri; null literal (ya da null'un As dönüşümü) için None; sabit değilse istisna."""
        while dugum is not None and dugum.get("type") == "As":
            dugum = dugum.get("operand")
        if dugum is None or dugum.get("type") == "Null":
            return None
        if dugum.get("type") == "Literal" and dugum.get("valueType", "").endswith("}String"):
            return str(dugum["value"])
        raise AltKumeDisi("Message: sabit olmayan kod/önem/ileti")

    MESAJ_ONEMLERI = ("Trace", "Message", "Warning", "Error")

    def _e_Message(self, n, lib, kapsam):
        """Message (Ek B): sonuç kaynağın kendisidir; koşul doğruysa ileti üretilir ve önem 'Error' ise değerlendirme
        hata ile durur (öteki önemler değeri etkilemez; null önem 'Message' sayılır). Önem, kod ve ileti sabit
        olmalı. Önemde büyük/küçük harf duyarlılığı yazılı değil (B11): yalnız yazılı dört biçim kabul edilir."""
        onem = self._sabit_dize_dugumu(n.get("severity"))
        for alan in ("code", "message"):
            self._sabit_dize_dugumu(n.get(alan))
        if onem is not None and onem not in self.MESAJ_ONEMLERI:
            raise AltKumeDisi(f"Message: tanımsız önem: {onem}")
        kaynak = self.ifade(n["source"], lib, kapsam)
        kosul = self.ifade(n["condition"], lib, kapsam)
        if kosul.tip not in ("Boolean", "Any"):
            raise AltKumeDisi(f"Message: koşul tipi {kosul.tip}")
        if onem == "Error":
            self._hata_ekle(dogru_mu(kosul), "Message: Error")
        return kaynak

    def _e_IsNull(self, n, lib, kapsam):
        (a,) = self._ops(n, lib, kapsam)
        return D("Boolean", F, a.nul)

    def _e_IsTrue(self, n, lib, kapsam):
        (a,) = self._ops(n, lib, kapsam)
        return D("Boolean", F, dogru_mu(a))

    def _e_IsFalse(self, n, lib, kapsam):
        (a,) = self._ops(n, lib, kapsam)
        return D("Boolean", F, yanlis_mi(a))

    def _e_Coalesce(self, n, lib, kapsam):
        ops = self._ops(n, lib, kapsam)
        if len(ops) == 1 and ops[0].tip == "List":
            ls = ops[0]
            ciftler = [(z3.And(z3.Not(ls.nul), m), e) for m, e in ls.v]
        else:
            ciftler = [(T, o) for o in ops]
        ciftler = [(m, e) for m, e in ciftler if e.tip != "Any"]
        if not ciftler:
            return null_deger("Any")  # Coalesce({}) ve Coalesce(null, null) = null
        tip = ciftler[0][1].tip
        sonuc = null_deger(tip)
        for m, o in reversed(ciftler):
            _skaler(o, "Coalesce")
            al = z3.And(m, z3.Not(o.nul))
            sonuc = D(tip, z3.If(al, F, sonuc.nul), z3.If(al, o.v, sonuc.v), birim=o.birim or sonuc.birim)
        return sonuc

    # ---- karşılaştırma ----
    def _iki_hazirla(self, a, b, baglam):
        a, b = _hizala(a, b)
        _skaler(a, baglam)
        _skaler(b, baglam)
        if a.tip == "Quantity" and a.birim != b.birim:
            raise AltKumeDisi(f"farklı birimler: {a.birim} / {b.birim}")
        return a, b

    def _karsilastir_d(self, n, a, b, op, hassasiyet_izinli=True):
        a, b = self._iki_hazirla(a, b, n["type"])
        if a.tip == "Code":
            raise AltKumeDisi("Code eşitliği/sıralaması (display/version alanları modellenmedi; denklik kullanın)")
        if a.tip == "String" and op != "eq":
            raise AltKumeDisi("dize sıralaması")
        av, bv = a.v, b.v
        p = n.get("precision")
        if p:
            if not hassasiyet_izinli:
                raise AltKumeDisi(f"hassasiyetli karşılaştırma: {n['type']}")
            av, bv = self._hassas_anahtar(a, p), self._hassas_anahtar(b, p)
        return D("Boolean", z3.Or(a.nul, b.nul), _OPS[op](av, bv))

    def _hassas_anahtar(self, x, p):
        """Hassasiyetli karşılaştırma anahtarı: verilen hassasiyete kadar aynı olan değerler aynı anahtarı alır."""
        if x.tip == "Date":
            if p == "Day":
                return x.v
            if p in ("Month", "Year"):
                y, m, _ = _gun_bilesenleri(x.v)
                return y * 12 + m if p == "Month" else y
            raise AltKumeDisi(f"Date hassasiyeti: {p}")
        if x.tip == "DateTime":
            if p in ("Hour", "Minute", "Second", "Millisecond"):
                return _floor_div(x.v, MS[p])  # değerlendirme saat dilimine normalleştirilir (UTC, V2)
            if p in ("Day", "Month", "Year"):
                self._takvim_dilimi()
                gun = _floor_div(x.v, GUN_MS)
                if p == "Day":
                    return gun
                y, m, _ = _gun_bilesenleri(gun)
                return y * 12 + m if p == "Month" else y
            raise AltKumeDisi(f"DateTime hassasiyeti: {p} (hafta karşılaştırması tanımsız)")
        raise AltKumeDisi(f"hassasiyetli karşılaştırma: {x.tip}")

    def _karsilastir(self, n, lib, kapsam, op, hassasiyet_izinli=True):
        a, b = self._ops(n, lib, kapsam)
        return self._karsilastir_d(n, a, b, op, hassasiyet_izinli)

    def _e_Less(self, n, lib, kapsam):
        return self._karsilastir(n, lib, kapsam, "lt", False)

    def _e_LessOrEqual(self, n, lib, kapsam):
        return self._karsilastir(n, lib, kapsam, "le", False)

    def _e_Greater(self, n, lib, kapsam):
        return self._karsilastir(n, lib, kapsam, "gt", False)

    def _e_GreaterOrEqual(self, n, lib, kapsam):
        return self._karsilastir(n, lib, kapsam, "ge", False)

    def _e_Equal(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        if a.tip == "Interval" or b.tip == "Interval":
            return self._aralik_iliskisi(n, a, b, "esit")
        return self._karsilastir_d(n, a, b, "eq", False)

    def _e_NotEqual(self, n, lib, kapsam):
        return kleene_not(self._e_Equal(n, lib, kapsam))

    def _e_Equivalent(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        a, b = self._iki_hazirla(a, b, n["type"])
        if a.tip == "String":
            raise AltKumeDisi("dize denkliği (büyük/küçük harf ve boşluk normalleştirmesi)")
        return _denk(a, b)

    def _e_Before(self, n, lib, kapsam):
        return self._zaman_iliskisi(n, lib, kapsam, "lt")

    def _e_After(self, n, lib, kapsam):
        return self._zaman_iliskisi(n, lib, kapsam, "gt")

    def _e_SameOrBefore(self, n, lib, kapsam):
        return self._zaman_iliskisi(n, lib, kapsam, "le")

    def _e_SameOrAfter(self, n, lib, kapsam):
        return self._zaman_iliskisi(n, lib, kapsam, "ge")

    def _e_SameAs(self, n, lib, kapsam):
        return self._zaman_iliskisi(n, lib, kapsam, "eq")

    def _zaman_iliskisi(self, n, lib, kapsam, op):
        a, b = self._ops(n, lib, kapsam)
        if a.tip == "Interval" or b.tip == "Interval":
            return self._aralik_iliskisi(n, a, b, {"lt": "once", "gt": "sonra", "le": "ayni_once",
                                                   "ge": "ayni_sonra", "eq": "esit"}[op])
        sayisal = ("DateTime", "Date", "Integer", "Decimal", "Any")
        if a.tip not in sayisal or b.tip not in sayisal:
            raise AltKumeDisi(f"{n['type']}: {a.tip}, {b.tip}")
        return self._karsilastir_d(n, a, b, op, True)

    # ---- aralık ilişkileri (Start/End semantiğiyle; CQL 1.5.3/2.0.0, Interval Operators) ----
    def _uc_ciftleri(self, n, a, b):
        def uclar(x):
            if x.tip == "Interval":
                return _uc(x, True), _uc(x, False), x.nokta
            _skaler(x, n["type"])
            return x, x, x.tip  # nokta, birim aralık gibi
        sa, ea, ta = uclar(a)
        sb, eb, tb = uclar(b)
        tip = ta if ta not in (None, "Any") else tb
        sa, sb = _hizala(sa, sb)
        ea, eb = _hizala(ea, eb)
        sa, eb = _hizala(sa, eb)
        ea, sb = _hizala(ea, sb)
        p = n.get("precision")
        if p:
            if tip not in ("DateTime", "Date"):
                raise AltKumeDisi(f"hassasiyetli aralık ilişkisi: {tip}, {p}")
            sa, ea, sb, eb = [x if x.tip == "Any" else D(x.tip, x.nul, self._hassas_anahtar(x, p))
                              for x in (sa, ea, sb, eb)]
        return sa, ea, sb, eb, tip

    def _aralik_iliskisi(self, n, a, b, iliski):
        sa, ea, sb, eb, tip = self._uc_ciftleri(n, a, b)

        def k(x, y, op):
            return D("Boolean", z3.Or(x.nul, y.nul), _OPS[op](x.v, y.v))

        def esit():
            return kleene_and(k(sa, sb, "eq"), k(ea, eb, "eq"))

        if iliski in ("bulusur_once", "bulusur_sonra", "bulusur"):
            if n.get("precision") or tip not in ADIM:
                raise AltKumeDisi("meets: hassasiyet ya da nokta tipi")
            adim = _sabit(tip, ADIM[tip])
            once = D("Boolean", z3.Or(ea.nul, sb.nul), ea.v + adim == sb.v)
            sonra = D("Boolean", z3.Or(sa.nul, eb.nul), sa.v == eb.v + adim)
            r = {"bulusur_once": once, "bulusur_sonra": sonra, "bulusur": kleene_or(once, sonra)}[iliski]
        else:
            ortusur = kleene_and(k(ea, sb, "ge"), k(sa, eb, "le"))
            icinde = kleene_and(k(sa, sb, "ge"), k(ea, eb, "le"))
            kapsar = kleene_and(k(sa, sb, "le"), k(ea, eb, "ge"))
            r = {
                "once": lambda: k(ea, sb, "lt"),
                "sonra": lambda: k(sa, eb, "gt"),
                "ayni_once": lambda: k(ea, sb, "le"),
                "ayni_sonra": lambda: k(sa, eb, "ge"),
                "esit": esit,
                "icinde": lambda: icinde,
                "kapsar": lambda: kapsar,
                "tam_icinde": lambda: kleene_and(icinde, kleene_not(esit())),
                "tam_kapsar": lambda: kleene_and(kapsar, kleene_not(esit())),
                "ortusur": lambda: ortusur,
                "ortusur_once": lambda: kleene_and(ortusur, k(sa, sb, "lt")),
                "ortusur_sonra": lambda: kleene_and(ortusur, k(ea, eb, "gt")),
                "baslar": lambda: kleene_and(k(sa, sb, "eq"), k(ea, eb, "le")),
                "biter": lambda: kleene_and(k(sa, sb, "ge"), k(ea, eb, "eq")),
            }[iliski]()
        # "If either argument is null, the result is null."
        return D("Boolean", z3.Or(r.nul, a.nul, b.nul), r.v)

    def _aralik_aralik(iliski, nokta_kip=None):  # noqa: N805 (sınıf gövdesinde fabrika)
        def f(self, n, lib, kapsam):
            a, b = self._ops(n, lib, kapsam)
            if nokta_kip == "sol" and a.tip not in ("Interval",) and b.tip == "Interval":
                return self._nokta_aralikta(n, a, b, iliski)
            if nokta_kip == "sag" and b.tip not in ("Interval",) and a.tip == "Interval":
                return self._nokta_aralikta(n, b, a, iliski)
            if a.tip not in ("Interval", "Any") or b.tip not in ("Interval", "Any"):
                raise AltKumeDisi(f"{n['type']}: {a.tip}, {b.tip}")
            return self._aralik_iliskisi(n, a, b, iliski)
        return f

    _e_IncludedIn = _aralik_aralik("icinde", "sol")
    _e_Includes = _aralik_aralik("kapsar", "sag")
    _e_ProperIncludedIn = _aralik_aralik("tam_icinde", "sol")
    _e_ProperIncludes = _aralik_aralik("tam_kapsar", "sag")
    _e_Overlaps = _aralik_aralik("ortusur")
    _e_OverlapsBefore = _aralik_aralik("ortusur_once")
    _e_OverlapsAfter = _aralik_aralik("ortusur_sonra")
    _e_Meets = _aralik_aralik("bulusur")
    _e_MeetsBefore = _aralik_aralik("bulusur_once")
    _e_MeetsAfter = _aralik_aralik("bulusur_sonra")
    _e_Starts = _aralik_aralik("baslar")
    _e_Ends = _aralik_aralik("biter")

    def _nokta_aralikta(self, n, x, iv, iliski):
        """Nokta–aralık biçimleri: included in / includes = In / Contains; properly ... = ProperIn / ProperContains.

        ProperIn, ELM mantıksal spesifikasyonuna göre (1.5.3 ve 2.0.0): nokta Start'tan büyük ve End'den küçükse
        doğru; ilk işlenen null ise null; ikinci işlenen null ise yanlış. Spesifikasyonun Ek B'si (CQL başvurusu)
        nokta biçimini "aralıkta ve aralık yalnız o noktadan oluşan birim aralık değil" diye tanımlar; uç noktada
        iki metin ayrışır (B2). Çevirici ELM'yi çevirdiği için ELM tanımını izler (cqf-js ve resmi testler de öyle;
        cql-execution 4.0.0-beta.1 Ek B'yi izliyor)."""
        if n.get("precision"):
            raise AltKumeDisi("hassasiyetli nokta-aralık ilişkisi")
        if iv.tip == "Any":
            return D("Boolean", F, F)
        if iv.tip != "Interval":
            raise AltKumeDisi(f"{n['type']}: {iv.tip}")
        if iliski in ("icinde", "kapsar"):
            return _aralikta(x, iv)
        s, e = _uc(iv, True), _uc(iv, False)
        x2, s = _hizala(x, s)
        _, e = _hizala(x, e)
        r = kleene_and(D("Boolean", z3.Or(s.nul, x2.nul), s.v < x2.v),
                       D("Boolean", z3.Or(e.nul, x2.nul), x2.v < e.v))
        return D("Boolean", z3.And(z3.Not(iv.nul), r.nul), z3.And(z3.Not(iv.nul), r.v))

    def _e_ProperIn(self, n, lib, kapsam):
        x, iv = self._ops(n, lib, kapsam)
        return self._nokta_aralikta(n, x, iv, "tam_icinde")

    def _e_ProperContains(self, n, lib, kapsam):
        iv, x = self._ops(n, lib, kapsam)
        return self._nokta_aralikta(n, x, iv, "tam_kapsar")

    # ---- aritmetik ----
    def _e_Add(self, n, lib, kapsam):
        return self._aritmetik(n, lib, kapsam, "+")

    def _e_Subtract(self, n, lib, kapsam):
        return self._aritmetik(n, lib, kapsam, "-")

    def _e_Multiply(self, n, lib, kapsam):
        return self._aritmetik(n, lib, kapsam, "*")

    def _aritmetik(self, n, lib, kapsam, op):
        a, b = self._ops(n, lib, kapsam)
        a, b = _hizala(a, b)
        if a.tip in ("DateTime", "Date") and b.tip == "Quantity" and op in "+-":
            return self._zaman_aritmetigi(n, a, b, op)
        if a.tip == "Quantity" and b.tip == "Quantity" and a.birim == b.birim and op in "+-":
            v = a.v + b.v if op == "+" else a.v - b.v
            return D("Quantity", z3.Or(a.nul, b.nul, z3.Not(_temsil_edilir("Decimal", v))), v, birim=a.birim)
        if a.tip not in ("Integer", "Decimal") or a.tip != b.tip:
            raise AltKumeDisi(f"aritmetik: {a.tip} {op} {b.tip}")
        v = {"+": a.v + b.v, "-": a.v - b.v, "*": a.v * b.v}[op]
        return D(a.tip, z3.Or(a.nul, b.nul, z3.Not(_temsil_edilir(a.tip, v))), v)

    def _zaman_aritmetigi(self, n, a, b, op):
        """Date/DateTime +/- sabit tamsayı süre. Yıl ve ay takvimle (ayda gün yoksa ayın son günü); hafta, gün ve
        altı sabit uzunlukta. Sonuç CQL aralığı dışındaysa çalışma zamanı hatası."""
        bv = z3.simplify(b.v)
        if not (z3.is_rational_value(bv) and bv.denominator_as_long() == 1):
            raise AltKumeDisi("kesirli ya da değişken süre")
        adet = bv.numerator_as_long() * (1 if op == "+" else -1)
        birim = TAKVIM_BIRIM.get(b.birim)
        nul = z3.Or(a.nul, b.nul)
        if a.tip == "Date":
            if birim is None:
                raise AltKumeDisi(f"Date +/- {b.birim}: birim yıl, ay, hafta ya da gün olmalı")
            r = a.v + adet * {"Week": 7, "Day": 1}[birim] if birim in ("Week", "Day") else _takvim_ekle(a.v, adet, birim)
        elif birim in ("Year", "Month"):
            self._takvim_dilimi()
            r = _takvim_ekle(a.v / GUN_MS, adet, birim) * GUN_MS + a.v % GUN_MS
        else:
            if b.birim not in MS:
                raise AltKumeDisi(f"zaman birimi: {b.birim}")
            r = a.v + adet * MS[b.birim]
        self._hata_ekle(z3.And(z3.Not(nul), z3.Or(r < _sabit(a.tip, MIN_DEGER[a.tip]), r > _sabit(a.tip, MAX_DEGER[a.tip]))),
                        f"{a.tip} aralık dışı (konum {n.get('locator')})")
        return D(a.tip, nul, r)

    def _e_Divide(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        a, b = _hizala(a, b)
        if a.tip != "Decimal" or b.tip != "Decimal":
            raise AltKumeDisi(f"Divide: {a.tip}/{b.tip}")
        self.uyarilar.append("Divide: 8 haneli Decimal yuvarlaması modellenmedi (aşırı yaklaşıklama)")
        v = z3.If(b.v == 0, z3.RealVal(0), a.v / b.v)
        return D("Decimal", z3.Or(a.nul, b.nul, b.v == 0, z3.Not(_temsil_edilir("Decimal", v))), v)

    def _e_TruncatedDivide(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        a, b = _hizala(a, b)
        if a.tip != "Integer" or b.tip != "Integer":
            raise AltKumeDisi("TruncatedDivide yalnız Integer")
        v = z3.If(b.v == 0, z3.IntVal(0), _trunc_div(a.v, b.v))
        return D("Integer", z3.Or(a.nul, b.nul, b.v == 0, z3.Not(_temsil_edilir("Integer", v))), v)

    def _e_Modulo(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        a, b = _hizala(a, b)
        if a.tip != "Integer" or b.tip != "Integer":
            raise AltKumeDisi("Modulo yalnız Integer")
        r = a.v - b.v * _trunc_div(a.v, b.v)
        return D("Integer", z3.Or(a.nul, b.nul, b.v == 0), z3.If(b.v == 0, z3.IntVal(0), r))

    def _e_Negate(self, n, lib, kapsam):
        o = n["operand"]
        if o.get("type") == "Literal" and o.get("valueType", "").endswith("Integer"):
            # -2147483648 ELM'de Negate(2147483648) olarak gelir; aralık denetimi negatif değere yapılır.
            v = -int(o["value"])
            if not MIN_DEGER["Integer"] <= v <= MAX_DEGER["Integer"]:
                self._hata_ekle(T, f"Integer literal aralık dışı: {v}")
            return D("Integer", F, z3.IntVal(v))
        (a,) = self._ops(n, lib, kapsam)
        if a.tip == "Quantity":
            return D("Quantity", a.nul, -a.v, birim=a.birim)
        if a.tip == "Any":
            return a
        if a.tip not in ("Integer", "Decimal"):
            raise AltKumeDisi(f"Negate: {a.tip}")
        return D(a.tip, z3.Or(a.nul, z3.Not(_temsil_edilir(a.tip, -a.v))), -a.v)

    def _e_Abs(self, n, lib, kapsam):
        (a,) = self._ops(n, lib, kapsam)
        if a.tip not in ("Integer", "Decimal"):
            raise AltKumeDisi(f"Abs: {a.tip}")
        v = z3.If(a.v < 0, -a.v, a.v)
        return D(a.tip, z3.Or(a.nul, z3.Not(_temsil_edilir(a.tip, v))), v)

    def _ondalik(self, n, lib, kapsam):
        x = self._tek(n, lib, kapsam)
        if x.tip == "Any":
            return null_deger("Decimal")
        if x.tip == "Integer":
            return D("Decimal", x.nul, z3.ToReal(x.v))
        if x.tip != "Decimal":
            raise AltKumeDisi(f"{n['type']}: {x.tip}")
        return x

    def _tamsayiya(self, x, v):
        return D("Integer", z3.Or(x.nul, z3.Not(_temsil_edilir("Integer", v))), v)

    def _e_Floor(self, n, lib, kapsam):
        x = self._ondalik(n, lib, kapsam)
        return self._tamsayiya(x, z3.ToInt(x.v))

    def _e_Ceiling(self, n, lib, kapsam):
        x = self._ondalik(n, lib, kapsam)
        return self._tamsayiya(x, -z3.ToInt(-x.v))

    def _e_Truncate(self, n, lib, kapsam):
        x = self._ondalik(n, lib, kapsam)
        return self._tamsayiya(x, z3.If(x.v >= 0, z3.ToInt(x.v), -z3.ToInt(-x.v)))

    def _e_Round(self, n, lib, kapsam):
        x = self._ondalik(n, lib, kapsam)
        p = self._sabit_deger(n["precision"], lib, kapsam) if n.get("precision") is not None else 0
        p = 0 if p is None else p
        if not isinstance(p, int) or p < 0 or p > 8:
            raise AltKumeDisi(f"Round hassasiyeti: {p}")
        k = 10**p
        y = x.v * k
        yarim = z3.RealVal("1/2")
        # "traditional round": 0.5 -> 1, -0.5 -> -1 (sıfırdan uzağa)
        r = z3.If(y >= 0, z3.ToInt(y + yarim), -z3.ToInt(-y + yarim))
        return D("Decimal", x.nul, z3.ToReal(r) / k)

    def _ardil(self, n, lib, kapsam, yon):
        (x,) = self._ops(n, lib, kapsam)
        if x.tip not in ADIM:
            raise AltKumeDisi(f"{n['type']}: {x.tip}")
        adim = _sabit(x.tip, ADIM[x.tip])
        sinir = _sabit(x.tip, (MIN_DEGER if yon < 0 else MAX_DEGER)[x.tip])
        # Tipin uç değerinde null (CQL 1.5.3 ve 2.0.0).
        return D(x.tip, z3.Or(x.nul, x.v == sinir), x.v - adim if yon < 0 else x.v + adim)

    def _e_Predecessor(self, n, lib, kapsam):
        return self._ardil(n, lib, kapsam, -1)

    def _e_Successor(self, n, lib, kapsam):
        return self._ardil(n, lib, kapsam, 1)

    # ---- zaman farkları ----
    def _e_DurationBetween(self, n, lib, kapsam):
        a, b = self._zaman_cifti(n, lib, kapsam)
        return self._sure(a, b, n.get("precision"))

    def _sure(self, a, b, p):
        """Tam takvim dönemi sayısı (DurationBetween, CalculateAgeAt). Hafta ve altı geçen süreyle (sıfıra doğru
        kesilir), yıl ve ay takvimle (CQL Ek H)."""
        nul = z3.Or(a.nul, b.nul)
        if a.tip == "DateTime":
            if p in ("Week", "Day", "Hour", "Minute", "Second", "Millisecond"):
                if p in ("Week", "Day"):
                    # Ofsetler yalnız saat ve altı hassasiyette normalleştirilir; gün ve hafta yerel değerlerle.
                    self._takvim_dilimi()
                return D("Integer", nul, _trunc_div(b.v - a.v, z3.IntVal(MS[p])))
            if p in ("Year", "Month"):
                self._takvim_dilimi()
                return D("Integer", nul, _takvim_suresi(p, a.v / GUN_MS, a.v % GUN_MS, b.v / GUN_MS, b.v % GUN_MS))
        elif a.tip == "Date":
            if p in ("Week", "Day"):
                return D("Integer", nul, _trunc_div(b.v - a.v, z3.IntVal(7 if p == "Week" else 1)))
            if p in ("Year", "Month"):
                return D("Integer", nul, _takvim_suresi(p, a.v, 0, b.v, 0))
        raise AltKumeDisi(f"süre hassasiyeti: {a.tip}, {p}")

    def _e_DifferenceBetween(self, n, lib, kapsam):
        a, b = self._zaman_cifti(n, lib, kapsam)
        p = n.get("precision")
        nul = z3.Or(a.nul, b.nul)
        if a.tip == "DateTime":
            if p in ("Hour", "Minute", "Second", "Millisecond"):
                return D("Integer", nul, _floor_div(b.v, MS[p]) - _floor_div(a.v, MS[p]))
            if p not in ("Day", "Week", "Month", "Year"):
                raise AltKumeDisi(f"fark hassasiyeti: {p}")
            self._takvim_dilimi()
            ga, gb = _floor_div(a.v, GUN_MS), _floor_div(b.v, GUN_MS)
        else:
            ga, gb = a.v, b.v
        if p == "Day":
            return D("Integer", nul, gb - ga)
        if p == "Week":
            return D("Integer", nul, _hafta_no(gb) - _hafta_no(ga))  # sınır Pazar
        if p in ("Month", "Year"):
            ya, ma, _ = _gun_bilesenleri(ga)
            yb, mb, _ = _gun_bilesenleri(gb)
            return D("Integer", nul, (yb - ya) * 12 + (mb - ma) if p == "Month" else yb - ya)
        raise AltKumeDisi(f"fark hassasiyeti: {a.tip}, {p}")

    def _zaman_cifti(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        a, b = _hizala(a, b)
        if a.tip != b.tip or a.tip not in ("DateTime", "Date"):
            raise AltKumeDisi(f"{n['type']}: {a.tip}, {b.tip}")
        return a, b

    def _e_CalculateAgeAt(self, n, lib, kapsam):
        a, b = self._ops(n, lib, kapsam)
        a, b = _hizala(a, b)
        if a.tip == "Any" and b.tip == "Any":
            return null_deger("Integer")
        if a.tip != b.tip or a.tip not in ("DateTime", "Date"):
            raise AltKumeDisi(f"CalculateAgeAt: {a.tip}, {b.tip}")
        return self._sure(a, b, n.get("precision"))

    def _e_CalculateAge(self, n, lib, kapsam):
        # Date için bugüne, DateTime için şimdiye göre yaş (CQL: CalculateAgeAt(D, Today()) / (D, Now())).
        (a,) = self._ops(n, lib, kapsam)
        if a.tip == "Any":
            return null_deger("Integer")
        if a.tip == "Date":
            return self._sure(a, self._bugun(), n.get("precision"))
        if a.tip == "DateTime":
            return self._sure(a, self._e_Now(n, lib, kapsam), n.get("precision"))
        raise AltKumeDisi(f"CalculateAge: {a.tip}")

    # ---- koşullar ----
    def _e_If(self, n, lib, kapsam):
        c = self.ifade(n["condition"], lib, kapsam)
        tc = dogru_mu(c)
        # Koşulu sabite indirgenen dal hiç çalışmaz; çevrilmez (ör. seçim tipinde bulunmayan seçenek için `is`).
        sabit = z3.simplify(tc)
        if z3.is_true(sabit):
            return self._dalda(T, n["then"], lib, kapsam)
        if z3.is_false(sabit):
            return self._dalda(T, n["else"], lib, kapsam)
        a = self._dalda(tc, n["then"], lib, kapsam)
        b = self._dalda(z3.Not(tc), n["else"], lib, kapsam)
        return _sec(tc, a, b)

    def _e_Case(self, n, lib, kapsam):
        karsi = self.ifade(n["comparand"], lib, kapsam) if n.get("comparand") else None
        onceki_yok, parcalar = T, []
        for item in n["caseItem"]:
            w = self._dalda(onceki_yok, item["when"], lib, kapsam)
            kosul = dogru_mu(_denk(*_hizala(karsi, w))) if karsi is not None else dogru_mu(w)
            sabit = z3.simplify(kosul)
            if z3.is_false(sabit):
                continue  # dal hiç çalışmaz; çevrilmez
            th = self._dalda(z3.And(onceki_yok, kosul), item["then"], lib, kapsam)
            parcalar.append((kosul, th))
            onceki_yok = z3.And(onceki_yok, z3.Not(kosul))
            if z3.is_true(sabit):
                break  # sonraki dallar ve else hiç çalışmaz
        if z3.is_false(z3.simplify(onceki_yok)):
            sonuc = parcalar[-1][1]
            parcalar = parcalar[:-1]
        else:
            sonuc = self._dalda(onceki_yok, n["else"], lib, kapsam)
        for kosul, th in reversed(parcalar):
            sonuc = _sec(kosul, th, sonuc)
        return sonuc

    # ---- aralık ve liste üyeliği ----
    def _e_In(self, n, lib, kapsam):
        x, kap = self._ops(n, lib, kapsam)
        return self._uyelik(n, x, kap)

    def _e_Contains(self, n, lib, kapsam):
        kap, x = self._ops(n, lib, kapsam)
        return self._uyelik(n, x, kap)

    def _uyelik(self, n, x, kap):
        if n.get("precision"):
            raise AltKumeDisi(f"hassasiyetli {n['type']}")
        if kap.tip == "Any":
            return D("Boolean", F, F)  # ikinci işlenen null -> yanlış
        if kap.tip == "Interval":
            return _aralikta(x, kap)
        if kap.tip == "List":
            return _listede(x, kap)
        raise AltKumeDisi(f"{n['type']}: {kap.tip}")

    def _e_Start(self, n, lib, kapsam):
        (iv,) = self._ops(n, lib, kapsam)
        return _uc(iv, alt=True)

    def _e_End(self, n, lib, kapsam):
        (iv,) = self._ops(n, lib, kapsam)
        return _uc(iv, alt=False)

    # ---- liste işlemleri (T2) ----
    def _liste(self, n, lib, kapsam, alan="operand"):
        ls = self._tek(n, lib, kapsam, alan)
        if ls.tip == "Any":
            return null_deger("List")
        if ls.tip != "List":
            raise AltKumeDisi(f"{n['type']}: liste değil ({ls.tip})")
        return ls

    def _secerek(self, ls, kosullar):
        """[(koşul, eleman)] listesinden ilk sağlananı seç; hiçbiri değilse null."""
        sonuc = _null_benzeri(ls.v[0][1]) if ls.v else null_deger(ls.nokta)
        for kosul, e in reversed(kosullar):
            sonuc = _sec(kosul, e, sonuc)
        return sonuc

    def _e_Exists(self, n, lib, kapsam):
        ls = self._liste(n, lib, kapsam)
        var = z3.Or([z3.And(m, z3.Not(e.nul)) for m, e in ls.v]) if ls.v else F
        return D("Boolean", F, z3.And(z3.Not(ls.nul), var))

    def _e_Count(self, n, lib, kapsam):
        ls = self._liste(n, lib, kapsam, "source")
        say = z3.Sum([z3.If(z3.And(m, z3.Not(e.nul)), 1, 0) for m, e in ls.v]) if ls.v else z3.IntVal(0)
        return D("Integer", F, z3.If(ls.nul, z3.IntVal(0), say))

    def _e_Length(self, n, lib, kapsam):
        x = self._tek(n, lib, kapsam)
        if x.tip == "String" or _imza(n, 0) == "String":
            x = _hizala(x, null_deger("String"))[0]
            # Null dize: ELM mantıksal spesifikasyonu 0, Ek B null der (çelişki B3). Resmi cql-tests
            # (LengthNullString) null bekler; çevirici iki metnin çeliştiği yerde resmi testlerin okumasını izler.
            # Liste için iki metin de 0 der (aşağıda).
            return D("Integer", x.nul, z3.Length(x.v))
        ls = self._liste(n, lib, kapsam)
        say = z3.Sum([z3.If(m, 1, 0) for m, _ in ls.v]) if ls.v else z3.IntVal(0)
        return D("Integer", F, z3.If(ls.nul, z3.IntVal(0), say))

    def _e_First(self, n, lib, kapsam):
        ls = self._liste(n, lib, kapsam, "source")
        return _null_yay(self._secerek(ls, ls.v), ls.nul)

    def _e_Last(self, n, lib, kapsam):
        ls = self._liste(n, lib, kapsam, "source")
        # son mevcut eleman: kendisinden sonra mevcut eleman olmayan
        kosullar = [(z3.And(m, *[z3.Not(mj) for mj, _ in ls.v[i + 1:]]), e) for i, (m, e) in enumerate(ls.v)]
        return _null_yay(self._secerek(ls, kosullar), ls.nul)

    def _e_SingletonFrom(self, n, lib, kapsam):
        ls = self._liste(n, lib, kapsam)
        if ls.v:
            say = z3.Sum([z3.If(m, 1, 0) for m, _ in ls.v])
            self._hata_ekle(z3.And(z3.Not(ls.nul), say > 1), f"singleton from: birden çok eleman (konum {n.get('locator')})")
        return _null_yay(self._secerek(ls, ls.v), ls.nul)

    def _e_Indexer(self, n, lib, kapsam):
        ls_d, i_d = n["operand"]
        ls = self.ifade(ls_d, lib, kapsam)
        if ls.tip == "String" or (ls.tip == "Any" and _imza(n, 0) == "String"):
            i = self.ifade(i_d, lib, kapsam)
            ls, i = _hizala(ls, null_deger("String"))[0], _hizala(i, null_deger("Integer"))[0]
            # 0 tabanlı; indis < 0 ya da >= uzunluk ise null (spesifikasyon "uzunluktan büyük" der; eşit
            # indis için de karakter yoktur).
            disari = z3.Or(i.v < 0, i.v >= z3.Length(ls.v))
            return D("String", z3.Or(ls.nul, i.nul, disari), z3.SubString(ls.v, i.v, 1))
        if ls.tip == "Any":
            return null_deger("Any")
        if ls.tip != "List":
            raise AltKumeDisi(f"Indexer: {ls.tip}")
        i = self.ifade(i_d, lib, kapsam)
        if i.tip not in ("Integer", "Any"):
            raise AltKumeDisi(f"Indexer: indis {i.tip}")
        sira, kosullar = z3.IntVal(0), []
        for m, e in ls.v:
            kosullar.append((z3.And(m, sira == i.v), e))
            sira = sira + z3.If(m, 1, 0)
        return _null_yay(self._secerek(ls, kosullar), z3.Or(ls.nul, i.nul))

    # ---- dizeler (v0.2) ----
    def _dize_ops(self, n, lib, kapsam, alanlar=None):
        """İşlenenleri dize/tamsayı olarak hizalar (tiplenmemiş null imzadaki tipe çevrilir)."""
        if alanlar is None:
            ops = self._ops(n, lib, kapsam)
        else:
            ops = [self.ifade(n[a], lib, kapsam) if n.get(a) is not None else None for a in alanlar]
        out = []
        for i, o in enumerate(ops):
            if o is None:
                out.append(None)
                continue
            tip = o.tip if o.tip != "Any" else (_imza(n, i) or "String")
            if tip not in ("String", "Integer", "Boolean", "Decimal", "DateTime", "Date"):
                raise AltKumeDisi(f"{n['type']}: işlenen tipi {tip}")
            out.append(_hizala(o, null_deger(tip))[0])
        return out

    def _uf_uygula(self, ad, argumanlar, sonuc_sort):
        """Yorumlanmamış fonksiyon. Ad ve imza deterministik: kopyalar (iki_kopya) aynı fonksiyonu paylaşır."""
        imza = tuple(a.sort() for a in argumanlar)
        anahtar = (ad, tuple(str(x) for x in imza), str(sonuc_sort))
        if anahtar not in self._uf:
            self._uf[anahtar] = z3.Function("uf_" + "_".join(anahtar[:1] + anahtar[1]), *imza, sonuc_sort)
            not_ = f"{ad}: yorumlanmamış fonksiyon (aşırı yaklaşıklama; karşı örnek sahte olabilir)"
            if not_ not in self.uyarilar:
                self.uyarilar.append(not_)
        return self._uf[anahtar](*argumanlar)

    def _e_Concatenate(self, n, lib, kapsam):
        ops = self._dize_ops(n, lib, kapsam)
        return D("String", z3.Or([o.nul for o in ops]), z3.Concat(*[o.v for o in ops]) if len(ops) > 1 else ops[0].v)

    def _e_Combine(self, n, lib, kapsam):
        ls = self._liste(n, lib, kapsam, "source")
        ayirici = self.ifade(n["separator"], lib, kapsam) if n.get("separator") is not None else null_deger("String")
        ayirici = _hizala(ayirici, null_deger("String"))[0]
        ayr = z3.If(ayirici.nul, dize_val(""), ayirici.v)  # null ayırıcı yok sayılır
        acc, ilk = dize_val(""), T
        for m, e in ls.v:
            if e.tip == "Any":
                continue
            e = _hizala(e, null_deger("String"))[0]
            al = z3.And(m, z3.Not(e.nul))  # null elemanlar yok sayılır
            acc = z3.If(al, z3.If(ilk, e.v, z3.Concat(acc, ayr, e.v)), acc)
            ilk = z3.And(ilk, z3.Not(al))
        # Spesifikasyon: kaynak null ya da boş liste ise null; null elemanlar "toplama işleçleriyle tutarlılık
        # için" yok sayılır. Toplama işleçleri hepsi null listede null verdiği için hepsi null liste de null verir.
        return D("String", z3.Or(ls.nul, ilk), acc)

    def _e_StartsWith(self, n, lib, kapsam):
        a, b = self._dize_ops(n, lib, kapsam)
        return D("Boolean", z3.Or(a.nul, b.nul), z3.PrefixOf(b.v, a.v))

    def _e_EndsWith(self, n, lib, kapsam):
        a, b = self._dize_ops(n, lib, kapsam)
        return D("Boolean", z3.Or(a.nul, b.nul), z3.SuffixOf(b.v, a.v))

    def _e_PositionOf(self, n, lib, kapsam):
        desen, arg = self._dize_ops(n, lib, kapsam, ("pattern", "string"))
        return D("Integer", z3.Or(desen.nul, arg.nul), z3.IndexOf(arg.v, desen.v, 0))

    def _e_LastPositionOf(self, n, lib, kapsam):
        desen, arg = self._dize_ops(n, lib, kapsam, ("pattern", "string"))
        return D("Integer", z3.Or(desen.nul, arg.nul), z3.LastIndexOf(arg.v, desen.v))

    def _e_Substring(self, n, lib, kapsam):
        st, bas, uz = self._dize_ops(n, lib, kapsam, ("stringToSub", "startIndex", "length"))
        # "startIndex aralık dışıysa null": aralık tanımsız (B4). Resmi cql-tests Substring('', 0) için '' bekler;
        # bu yüzden başlangıç uzunluğa eşitse sonuç boş dizedir, uzunluktan büyükse null.
        disari = z3.Or(bas.v < 0, bas.v > z3.Length(st.v))
        nul = z3.Or(st.nul, bas.nul, disari)
        if uz is None:
            return D("String", nul, z3.SubString(st.v, bas.v, z3.Length(st.v)))
        # null uzunluk verilmemiş gibi (sona kadar); negatif uzunluk boş dize (Z3 str.substr semantiği)
        uzv = z3.If(uz.nul, z3.Length(st.v), uz.v)
        return D("String", nul, z3.SubString(st.v, bas.v, uzv))

    def _e_ToString(self, n, lib, kapsam):
        (x,) = self._dize_ops(n, lib, kapsam)
        if x.tip == "String":
            return x
        if x.tip == "Integer":
            v = z3.If(x.v >= 0, z3.IntToStr(x.v), z3.Concat(dize_val("-"), z3.IntToStr(-x.v)))
        elif x.tip == "Boolean":
            v = z3.If(x.v, dize_val("true"), dize_val("false"))
        else:
            v = self._uf_uygula(f"ToString_{x.tip}", [x.v], z3.StringSort())
        return D("String", x.nul, v)

    def _dize_uf(self, n, lib, kapsam, ad, sonuc_tip, alanlar=None):
        ops = self._dize_ops(n, lib, kapsam, alanlar)
        sort = {"String": z3.StringSort(), "Boolean": z3.BoolSort()}[sonuc_tip]
        return D(sonuc_tip, z3.Or([o.nul for o in ops]), self._uf_uygula(ad, [o.v for o in ops], sort))

    def _e_Upper(self, n, lib, kapsam):
        return self._dize_uf(n, lib, kapsam, "Upper", "String")

    def _e_Lower(self, n, lib, kapsam):
        return self._dize_uf(n, lib, kapsam, "Lower", "String")

    def _e_Matches(self, n, lib, kapsam):
        return self._dize_uf(n, lib, kapsam, "Matches", "Boolean")

    def _e_ReplaceMatches(self, n, lib, kapsam):
        return self._dize_uf(n, lib, kapsam, "ReplaceMatches", "String")

    def _e_Max(self, n, lib, kapsam):
        return self._liste_uc(n, lib, kapsam, True)

    def _e_Min(self, n, lib, kapsam):
        return self._liste_uc(n, lib, kapsam, False)

    def _liste_uc(self, n, lib, kapsam, buyuk):
        ls = self._liste(n, lib, kapsam, "source")
        el = [(m, e) for m, e in ls.v if e.tip != "Any"]
        tip = el[0][1].tip if el else (ls.nokta or "Integer")
        if tip not in ("Integer", "Decimal", "DateTime", "Date", "Quantity"):
            raise AltKumeDisi(f"Max/Min: {tip}")
        acc = null_deger(tip)
        for m, e in el:
            _skaler(e, "Max/Min")
            gecerli = z3.And(m, z3.Not(e.nul))
            daha = e.v > acc.v if buyuk else e.v < acc.v
            acc = D(tip, z3.And(z3.Not(gecerli), acc.nul),
                    z3.If(z3.Not(gecerli), acc.v, z3.If(acc.nul, e.v, z3.If(daha, e.v, acc.v))), birim=e.birim)
        return D(tip, z3.Or(ls.nul, acc.nul), acc.v, birim=acc.birim)

    # ---- sorgular (T3) ----
    def _e_Query(self, n, lib, kapsam):
        kaynaklar = n.get("source") or []
        if len(kaynaklar) != 1:
            raise AltKumeDisi("çok kaynaklı sorgu")
        for alan in ("let", "relationship"):
            if n.get(alan):
                raise AltKumeDisi(f"sorgu: {alan}")
        if n.get("sort"):
            raise AltKumeDisi("sorgu: sort")
        if n.get("aggregate"):
            raise AltKumeDisi("sorgu: aggregate")
        k0 = kaynaklar[0]
        src = self.ifade(k0["expression"], lib, kapsam)
        if src.tip != "List":
            raise AltKumeDisi(f"tekil kaynaklı sorgu ({src.tip})")
        # Null kaynak (ör. null CodeableConcept'in coding listesi): sorgu sonucu null'dur. where/return
        # yalnız kaynak null değilken değerlendirilir (null listenin elemanları için hata koşulu doğmaz).
        var_mi = z3.Not(src.nul)
        ret = n.get("return")
        sonuc = []
        for m, e in src.v:
            ks = {**kapsam, k0["alias"]: e}
            tut = m if z3.is_true(z3.simplify(var_mi)) else z3.And(var_mi, m)
            if n.get("where") is not None:
                w = self._dalda(tut, n["where"], lib, ks)
                tut = z3.And(tut, dogru_mu(w))
            r = self._dalda(tut, ret["expression"], lib, ks) if ret else e
            sonuc.append((tut, r))
        if ret and ret.get("distinct", True):
            sonuc = _ayrik(sonuc)  # "By default, a query returns a list of distinct results"
        nokta = next((e.tip for _, e in sonuc if e.tip != "Any"), None if ret else src.nokta)
        return D("List", src.nul, sonuc, nokta=nokta)


_OPS = {"lt": lambda x, y: x < y, "le": lambda x, y: x <= y, "gt": lambda x, y: x > y,
        "ge": lambda x, y: x >= y, "eq": lambda x, y: x == y}


# ---- yardımcılar ----
def _veri_erisimi_var(n, turler=("Retrieve", "Query")) -> bool:
    if isinstance(n, dict):
        if n.get("type") in turler:
            return True
        return any(_veri_erisimi_var(v, turler) for k, v in n.items() if k not in ("annotation", "signature"))
    if isinstance(n, list):
        return any(_veri_erisimi_var(x, turler) for x in n)
    return False


_TERS_BOLU = chr(92)
_Z3_KACIS = re.compile(_TERS_BOLU * 2 + r"u\{([0-9a-fA-F]+)\}")


def _kacis(k: int) -> str:
    return f"{_TERS_BOLU}u{{{k:x}}}"


def dize_val(s: str):
    """Python dizesinden Z3 dize sabiti.

    Dizeler UTF-16 kod birimi dizisi olarak modellenir: Length, Indexer, PositionOf ve Substring JS ve Java
    motorlarında kod birimi sayar (spesifikasyon yalnız "karakter" der). BMP dışı bir karakter iki vekil
    (surrogate) kod birimine açılır. z3.StringVal girdideki u{...} kaçışlarını (ters bölüyle) yorumladığı için ters
    bölü ve vekiller kaçışla verilir; CQL dizesi olduğu gibi kalır."""
    parcalar = []
    for c in s:
        k = ord(c)
        if c == _TERS_BOLU or 0xD800 <= k <= 0xDFFF:
            parcalar.append(_kacis(k))
        elif k > 0xFFFF:
            k -= 0x10000
            parcalar.append(_kacis(0xD800 + (k >> 10)) + _kacis(0xDC00 + (k & 0x3FF)))
        else:
            parcalar.append(c)
    return z3.StringVal("".join(parcalar))


def dize_py(v) -> str:
    """Z3 dize sabitinden Python dizesi: u{...} kaçışları çözülür, vekil çiftleri birleştirilir (tek kalan vekil
    olduğu gibi kalır; motorlar da JSON'da tek vekil döndürebilir)."""
    s = _Z3_KACIS.sub(lambda m: chr(int(m.group(1), 16)), v.as_string())
    return s.encode("utf-16-le", "surrogatepass").decode("utf-16-le", "surrogatepass")


def _tip_anahtari(ts):
    """ELM tip belirtecinin karşılaştırma anahtarı (annotation, locator gibi alanlar yok sayılır)."""
    if not isinstance(ts, dict):
        return None
    t = ts.get("type")
    if t == "NamedTypeSpecifier":
        return ("N", ts.get("name"))
    if t == "ListTypeSpecifier":
        return ("L", _tip_anahtari(ts.get("elementType")))
    if t == "IntervalTypeSpecifier":
        return ("I", _tip_anahtari(ts.get("pointType")))
    if t == "ChoiceTypeSpecifier":
        return ("C", frozenset(_tip_anahtari(c) for c in (ts.get("choice") or ts.get("type_") or [])))
    if t == "TupleTypeSpecifier":
        return ("T", tuple(sorted((e.get("name"), _tip_anahtari(e.get("elementType") or e.get("type")))
                                  for e in ts.get("element") or [])))
    return ("?", json.dumps({k: v for k, v in ts.items() if k not in ("annotation", "localId", "locator")},
                            sort_keys=True))


def _islenen_tip_anahtari(op: dict):
    """FunctionDef işleneninin bildirilen tipi (operandTypeSpecifier ya da eski biçimde operandType)."""
    if op.get("operandTypeSpecifier"):
        return _tip_anahtari(op["operandTypeSpecifier"])
    return ("N", op["operandType"]) if op.get("operandType") else None


def _imza(n: dict, i: int) -> str | None:
    """ELM düğümünün imzasındaki i. işlenen tipi (ör. "String"); yoksa None."""
    imza = n.get("signature") or []
    if isinstance(imza, dict):
        imza = [imza]
    if i < len(imza) and isinstance(imza[i], dict):
        ad = imza[i].get("name", "")
        return ad.split("}")[-1] or None
    return None


def _skaler(x: D, baglam):
    if x.tip in ("Interval", "List", "Tuple", "Choice", "Opak", "ValueSet", "CodeSystem"):
        raise AltKumeDisi(f"{baglam}: {x.tip} desteklenmiyor")


def _null_benzeri(ornek: D) -> D:
    """Örnekle aynı yapıda null değer (yapısal seçimlerde dal hizalaması için)."""
    if ornek.tip == "Interval":
        lo, hi, lc, hc = ornek.v
        return D("Interval", T, (null_deger(lo.tip), null_deger(hi.tip), lc, hc), nokta=ornek.nokta)
    if ornek.tip == "List":
        return D("List", T, [(F, _null_benzeri(e)) for _, e in ornek.v], nokta=ornek.nokta)
    if ornek.tip == "Tuple" and isinstance(ornek.v, TembelDemet):
        return D("Tuple", T, TembelDemet(ornek.v.sinif, lambda k, y: _null_yapi(y)))
    if ornek.tip == "Tuple":
        return D("Tuple", T, {k: _null_benzeri(v) for k, v in ornek.v.items()})
    if ornek.tip == "Choice":
        sec = ornek.v.secenekler
        return D("Choice", T, SecimDeger(z3.IntVal(0), sec, lambda i: _null_yapi(sec[i][1])))
    d = null_deger(ornek.tip)
    d.birim = ornek.birim
    return d


def _null_yay(d: D, ek) -> D:
    """Değerin üst düzey null bayrağına ek koşulu ekler (ör. null demetin alanı null'dur)."""
    if z3.is_false(z3.simplify(ek)):
        return d
    return D(d.tip, z3.Or(d.nul, ek), d.v, birim=d.birim, nokta=d.nokta)


def _hizala(a: D | None, b: D | None):
    """Tiplenmemiş null'u karşı tarafın tipine (ve yapısına) çevirir."""
    if a is None or b is None:
        return a, b
    if a.tip == "Any" and b.tip != "Any" and z3.is_true(z3.simplify(a.nul)):
        a = _null_benzeri(b)
    if b.tip == "Any" and a.tip != "Any" and z3.is_true(z3.simplify(b.nul)):
        b = _null_benzeri(a)
    return a, b


def _denk(a: D, b: D) -> D:
    """CQL denkliği (~): iki null denktir; biri null ise yanlış. Code: sistem ve kod (display/version yok
    sayılır). Decimal/Quantity denkliği en az hassas işlenenin hassasiyetine bağlıdır: alt küme dışı."""
    a, b = _hizala(a, b)
    if a.tip in ("Decimal", "Quantity") or b.tip in ("Decimal", "Quantity"):
        raise AltKumeDisi("Decimal/Quantity denkliği (hassasiyete bağlı)")
    if a.tip == "Code" and b.tip == "Code":
        esit = z3.And(a.v[0] == b.v[0], a.v[1] == b.v[1])
    elif a.tip in ("Interval", "List", "Tuple", "Choice", "Opak") or b.tip in ("Interval", "List", "Tuple", "Choice", "Opak"):
        raise AltKumeDisi(f"denklik: {a.tip}")
    elif a.tip == "Any" and b.tip == "Any":
        return D("Boolean", F, z3.And(a.nul, b.nul))
    else:
        esit = a.v == b.v
    return D("Boolean", F, z3.Or(z3.And(a.nul, b.nul), z3.And(z3.Not(a.nul), z3.Not(b.nul), esit)))


def _yapisal_null_esit(a: D, b: D):
    """distinct için eşitlik: nulllar eşit; demetlerde alan alan (Bool terim)."""
    a, b = _hizala(a, b)
    if isinstance(a.v, (TembelDemet, SecimDeger)) or isinstance(b.v, (TembelDemet, SecimDeger)):
        raise AltKumeDisi("distinct/eşitlik: FHIR sınıf değerleri")
    if a.tip == "Tuple" and b.tip == "Tuple":
        if set(a.v) != set(b.v):
            return F
        alanlar = [_yapisal_null_esit(a.v[k], b.v[k]) for k in a.v]
        return z3.Or(z3.And(a.nul, b.nul), z3.And(z3.Not(a.nul), z3.Not(b.nul), *alanlar))
    if a.tip == "Code" and b.tip == "Code":
        return z3.Or(z3.And(a.nul, b.nul), z3.And(z3.Not(a.nul), z3.Not(b.nul), a.v[0] == b.v[0], a.v[1] == b.v[1]))
    _skaler(a, "distinct")
    _skaler(b, "distinct")
    if a.tip == "Any" or b.tip == "Any":
        return z3.And(a.nul, b.nul)
    if a.tip != b.tip:
        return F
    return z3.Or(z3.And(a.nul, b.nul), z3.And(z3.Not(a.nul), z3.Not(b.nul), a.v == b.v))


def _ayrik(ciftler):
    out = []
    for i, (m, e) in enumerate(ciftler):
        once = [z3.And(mj, _yapisal_null_esit(ej, e)) for mj, ej in ciftler[:i]]
        out.append((z3.And(m, z3.Not(z3.Or(once))) if once else m, e))
    return out


def _sec(kosul, a: D, b: D) -> D:
    """Koşula göre seçim (If/Case dalları, First/Last). Yapısal tiplerde alan alan."""
    a, b = _hizala(a, b)
    if a.tip == "Any" and b.tip == "Any":
        return D("Any", z3.If(kosul, a.nul, b.nul), F)
    if a.tip != b.tip:
        raise AltKumeDisi(f"If/Case dal tipleri: {a.tip} / {b.tip}")
    if a.tip == "Opak":
        raise AltKumeDisi("If/Case/First/Last: tipi bilinmeyen değer")
    nul = z3.If(kosul, a.nul, b.nul)
    if a.tip == "Interval":
        (alo, ahi, alc, ahc), (blo, bhi, blc, bhc) = a.v, b.v
        if (alc, ahc) != (blc, bhc):
            raise AltKumeDisi("If/Case: farklı kapalılıkta aralıklar")
        return D("Interval", nul, (_sec(kosul, alo, blo), _sec(kosul, ahi, bhi), alc, ahc), nokta=a.nokta or b.nokta)
    if a.tip == "Tuple" and (isinstance(a.v, TembelDemet) or isinstance(b.v, TembelDemet)):
        if not (isinstance(a.v, TembelDemet) and isinstance(b.v, TembelDemet) and a.v.sinif == b.v.sinif):
            raise AltKumeDisi("If/Case: farklı FHIR sınıfları")
        av, bv = a.v, b.v
        return D("Tuple", nul, TembelDemet(av.sinif, lambda k, y: _sec(kosul, av.get(k), bv.get(k))))
    if a.tip == "Choice":
        if a.v.secenekler != b.v.secenekler:
            raise AltKumeDisi("If/Case: farklı seçim tipleri")
        av, bv = a.v, b.v
        return D("Choice", nul, SecimDeger(z3.If(kosul, av.secim, bv.secim), av.secenekler,
                                           lambda i: _sec(kosul, av.alt(i), bv.alt(i))))
    if a.tip == "Tuple":
        if set(a.v) != set(b.v):
            raise AltKumeDisi("If/Case: farklı demet yapıları")
        return D("Tuple", nul, {k: _sec(kosul, a.v[k], b.v[k]) for k in a.v})
    if a.tip == "List":
        av, bv = list(a.v), list(b.v)
        while len(av) < len(bv):
            av.append((F, _null_benzeri(bv[len(av)][1])))
        while len(bv) < len(av):
            bv.append((F, _null_benzeri(av[len(bv)][1])))
        return D("List", nul, [(z3.If(kosul, ma, mb), _sec(kosul, ea, eb)) for (ma, ea), (mb, eb) in zip(av, bv)],
                 nokta=a.nokta or b.nokta)
    if a.tip == "Code":
        return D("Code", nul, (z3.If(kosul, a.v[0], b.v[0]), z3.If(kosul, a.v[1], b.v[1])))
    if a.tip in ("ValueSet", "CodeSystem"):
        raise AltKumeDisi(f"If/Case: {a.tip}")
    if a.tip == "Quantity" and a.birim and b.birim and a.birim != b.birim:
        raise AltKumeDisi(f"If/Case: farklı birimler {a.birim} / {b.birim}")  # birimsiz taraf tipli null'dur
    return D(a.tip, nul, z3.If(kosul, a.v, b.v), birim=a.birim or b.birim)


def _sabit(tip, deger):
    return z3.IntVal(deger) if tip in ("Integer", "DateTime", "Date") else z3.RealVal(str(deger))


def _bas(lo: D, lc: bool, tip):
    return lo.v if lc else lo.v + _sabit(tip, ADIM[tip])


def _bit(hi: D, hc: bool, tip):
    return hi.v if hc else hi.v - _sabit(tip, ADIM[tip])


def _aralikta(x: D, iv: D) -> D:
    """CQL 'in' (nokta, aralık): uç noktaya eşitse doğru; değilse sınır karşılaştırmaları
    (açık sınırda kesin, kapalı null sınırda doğru, açık null sınırda bilinmiyor). İlk işlenen null
    ise null; aralık null ise yanlış."""
    lo, hi, lc, hc = iv.v
    x, lo = _hizala(x, lo)
    _, hi = _hizala(x, hi)
    if x.tip == "Any":
        x = null_deger(iv.nokta)
    _skaler(x, "in")
    tip = iv.nokta
    # Sınır koşulu: kapalı null sınır = sınırsız (doğru); açık null sınır = bilinmiyor (null).
    if lc:
        alt = D("Boolean", F, z3.If(lo.nul, T, lo.v <= x.v))
    else:
        alt = D("Boolean", lo.nul, lo.v < x.v)
    if hc:
        ust = D("Boolean", F, z3.If(hi.nul, T, x.v <= hi.v))
    else:
        ust = D("Boolean", hi.nul, x.v < hi.v)
    r = kleene_and(alt, ust)
    # Açık null uç belirsizdir (min..diğer uç); nokta bilinen diğer uca eşitse sonuç yine doğrudur.
    ek = F
    if tip in ADIM:
        ek = z3.Or(
            z3.And(lo.nul if not lc else F, z3.Not(hi.nul), x.v == _bit(hi, hc, tip)),
            z3.And(hi.nul if not hc else F, z3.Not(lo.nul), x.v == _bas(lo, lc, tip)),
        )
    nul = z3.Or(x.nul, z3.And(z3.Not(ek), r.nul))
    v = z3.Or(ek, r.v)
    return D("Boolean", z3.And(z3.Not(iv.nul), nul), z3.And(z3.Not(iv.nul), v))


def _listede(x: D, ls: D) -> D:
    """CQL 'in' (eleman, liste): eşitlik semantiği, nulllar birbirine eşit. İlk işlenen null ise listede
    null var mı; liste null ise yanlış."""
    if x.tip == "Any" and ls.nokta not in (None, "Any"):
        x = null_deger(ls.nokta)
    _skaler(x, "in (liste)")
    el = [(m, _hizala(x, e)[1]) for m, e in ls.v]
    for _, e in el:
        _skaler(e, "in (liste)")
        if e.tip == "Code" or x.tip == "Code":
            raise AltKumeDisi("in (liste): Code eşitliği")
    null_var = z3.Or([z3.And(m, e.nul) for m, e in el]) if el else F
    eslesme = [z3.And(m, z3.Not(e.nul), e.v == x.v) for m, e in el if e.tip != "Any" and x.tip != "Any"]
    eslesme = z3.Or(eslesme) if eslesme else F
    return D("Boolean", F, z3.And(z3.Not(ls.nul), z3.If(x.nul, null_var, eslesme)))


def _uc(iv: D, alt: bool) -> D:
    """Start/End: kapalı null sınır -> tipin uç değeri; açık sınır -> ardıl/öncül;
    açık null sınır -> belirsizlik (burada null; aşırı yaklaşıklama). Aralık null ise null."""
    if iv.tip == "Any":
        return null_deger("Any")
    if iv.tip != "Interval":
        raise AltKumeDisi("Start/End: aralık değil")
    lo, hi, lc, hc = iv.v
    b, kapali = (lo, lc) if alt else (hi, hc)
    tip = iv.nokta
    if tip not in ADIM:
        if z3.is_true(z3.simplify(iv.nul)):
            return null_deger(tip)
        raise AltKumeDisi(f"Start/End nokta tipi: {tip}")
    if kapali:
        uc = _sabit(tip, (MIN_DEGER if alt else MAX_DEGER)[tip])
        return D(tip, iv.nul, z3.If(b.nul, uc, b.v))
    return D(tip, z3.Or(iv.nul, b.nul), _bas(b, False, tip) if alt else _bit(b, False, tip))


# ---- değerlendirme (çeviri doğrulaması için) ----
def degerlendir(d: D, atama: dict, serbest: dict[str, D]):
    """Serbest değişkenlere somut değer verip sonucu Python değerine çevirir.

    atama: {degisken_adi: None | bool | int | Fraction | str}; DateTime için ms, Date için gün sayısı (int).
    Null olamayan değişkenlerde (ör. liste uzunluğu) None verilirse varsayılan değer kullanılır.
    """
    alt = []
    for ad, s in serbest.items():
        val = atama.get(ad)
        if not (z3.is_true(s.nul) or z3.is_false(s.nul)):
            alt.append((s.nul, z3.BoolVal(val is None)))
        if val is None:
            alt.append((s.v, _varsayilan(s.tip)))
        elif s.tip == "Boolean":
            alt.append((s.v, z3.BoolVal(bool(val))))
        elif s.tip in ("Integer", "DateTime", "Date"):
            alt.append((s.v, z3.IntVal(int(val))))
        elif s.tip == "Decimal":
            alt.append((s.v, z3.RealVal(str(Fraction(val)))))
        elif s.tip == "String":
            alt.append((s.v, dize_val(val)))
    return _python(d, alt)


def _somut(t, alt):
    return z3.simplify(z3.substitute(t, *alt)) if alt else z3.simplify(t)


def _somut_bool(t, alt):
    v = _somut(t, alt)
    if z3.is_true(v):
        return True
    if z3.is_false(v):
        return False
    raise ValueError(f"Bool somutlaşmadı: {v}")


def _python(d: D, alt):
    if d.tip in ("ValueSet", "CodeSystem"):
        return d.v
    if _somut_bool(d.nul, alt):
        return None
    if d.tip == "Interval":
        lo, hi, lc, hc = d.v
        return {"low": _python(lo, alt), "high": _python(hi, alt), "lowClosed": lc, "highClosed": hc}
    if d.tip == "List":
        return [_python(e, alt) for m, e in d.v if _somut_bool(m, alt)]
    if d.tip == "Tuple":
        return {k: _python(v, alt) for k, v in d.v.items()}
    if d.tip == "Code":
        return ("Code", dize_py(_somut(d.v[0], alt)), dize_py(_somut(d.v[1], alt)))
    v = _somut(d.v, alt)
    if d.tip == "Boolean":
        return z3.is_true(v)
    if d.tip in ("Integer", "DateTime", "Date"):
        return v.as_long()
    if d.tip in ("Decimal", "Quantity"):
        return Fraction(v.numerator_as_long(), v.denominator_as_long())
    if d.tip == "String":
        return dize_py(v)
    raise ValueError(f"tip: {d.tip}")
