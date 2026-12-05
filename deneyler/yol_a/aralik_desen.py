"""Tam aralıklı girdilerde çıkan sapmaların değer düzeyinde desenleri (girdi_ablasyonu.py).

Raporlanan koşularda girdi aralıkları dardı (aday değerleri küçük sayılar, çözücü |n| <= 1000, Decimal üç ondalık).
Ablasyonun saf_tam kaynağı tipin tam aralığını kullanır; pilot koşu (tohum 99, 5 Ara 2026) bu aralıkta yeni
sapmalar verdi. Desenler pilottan sonra, yoklama (dört motorda sabit ifadeler) ve kaynak kodu okunarak yazıldı;
ana koşularda (tohum 5, 11–14) değiştirilmedi. Her desen yalnız kendi tanımlarında, kendi girdi koşulunda ve motorun
değerini sınırsız ya da double aritmetiğiyle yeniden hesaplayarak geçerlidir.

  INT_TASMA_SARMA       (cqf-js; katalog D17) Integer taşmasında null yerine 32 bitlik ikiye tümleyen sarması. Kâhin null
                        (Ek B Add/Subtract/Multiply: "cannot be represented ... null"); motor değeri sınırsız sonucun
                        sarmasına eşit. Bildirim: clinical_quality_language#1912 (açık). Resmi takımda görünür
                        (AddIntegerOverflow, SubtractIntegerOverflow, MultiplyIntegerOverflow).
  DEC_TASMA_DENETIMSIZ  (cqf-js; katalog D18) Decimal sonucu aralığı (|x| > 10^20 - 10^-8) aşınca null yerine sınırsız
                        değer. Motor değeri sınırsız kesin hesaba eşit. Bildirim: clinical_quality_language#1986.
  FLOAT64_DECIMAL       (cql-execution 3.3.2) Decimal IEEE 754 double: motor değeri aynı ifadenin soldan sağa double
                        hesabına eşit; double sonuç tam sayı değerliyse ve 32 bit dışındaysa motor bunu Integer
                        taşması sayıp null döner (lib/util/math.js overflowsOrUnderflows: Number.isInteger ->
                        isValidInteger; |x| >= 2^53 her double tam sayı değerli). Bildirim: cql-execution#201 (açık,
                        2021). D16 ile aynı kök neden; 4.0.0-beta.1'de düzelmiş (yoklama 5 Ara 2026).
  SURE_TASMA_SARMA      (cqf-js; katalog D19, açık nokta B14) Süre ve fark (Ek B Duration, Difference; sonuç tipi Integer) 32 bite sığmayınca
                        sarılıyor: DurationBetweenEvaluator ve DifferenceBetweenEvaluator ChronoUnit.between (Long)
                        sonucunu .toInt() ile kesiyor. Spesifikasyon sığmayan sonuç için kural koymuyor; kâhin kesin
                        sayıyı verir (cql-execution 3.3.2 ve beta ile aynı). Sarma her okumada yanlış (işaret bile
                        değişebiliyor: milliseconds between @2026-01-01 ve @2026-02-01 → −1.616.567.296). Desen,
                        kâhin değeri 32 bit dışındayken motor değerinin onun sarmasına eşit olmasını ister; yalnız
                        Aralıklar kütüphanesinin süre ve fark tanımlarında. Bildirim: clinical_quality_language#1987.

Desenler kütüphaneye bağlıdır (ctx["kutuphane"]); başka kütüphanede aynı adlı tanıma uygulanmaz.

Ana koşuların ilk sonucundan sonra eklenen desen (Dizeler, tohum 5, 11 ve 12 bittikten sonra; ilk sayılar
ablasyon/OpT4_t*_ilk.json dosyalarında, Dizeler bu desenle beş tohumda yeniden koşuldu):
  DIZE_LITERAL_KACIS    (cql-execution 3.3.2 ve 4.0.0-beta.1; katalog D20) StringLiteral.exec değeri
                        iki replace çağrısıyla döndürüyor: ters eğik çizgi + tek tırnak -> tek tırnak, ters eğik çizgi + çift tırnak -> çift tırnak (lib/elm/literal.js; yorum:
                        çevirmenin 2017'de kapanan #82 hatası için geçici çözüm). Değeri ters eğik çizgi + tırnak
                        içeren literalde ters eğik çizgi siliniyor. Düzenekte girdiler literal olarak verildiği için
                        desen, girdilere aynı dönüşüm uygulanınca kâhinin motor değerini vermesini ister.
                        Resmi takımda böyle bir literal yok; CDC, WHO HIV ve WHO aşılama kaynaklarında da yok.
                        Bildirim: cql-execution#428.
                        Bu girdilerde öteki desenlerden önce denenir: tohum 14'te yalnız değere bakan LASTPOS_BOS_DESEN
                        bir vakayı yutmuştu (S1 = Z, ters eğik çizgi, çift tırnak; motor Z" gördü, son konum 2).
                        Sıra değişince Dizeler beş tohumda bir kez daha koşuldu; önceki sonuçlar OpT4_t*_sira1.json.
"""
from __future__ import annotations

from fractions import Fraction

INT_MIN, INT_MAX = -2 ** 31, 2 ** 31 - 1
DEC_MAX = Fraction("99999999999999999999.99999999")
F01, F02, F03 = Fraction(1, 10), Fraction(2, 10), Fraction(3, 10)


def _g(atama, ad):
    for k, v in atama.items():
        if k.split(".")[-1] == ad:
            return v
    return None


def _sar(n):
    return ((n + 2 ** 31) % 2 ** 32) - 2 ** 31


def _int_disi(*xs):
    return any(not (INT_MIN <= x <= INT_MAX) for x in xs)


def _dec_disi(*xs):
    return any(abs(x) > DEC_MAX for x in xs)


# Tanım -> (girdi adları, sınırsız hesap: girdiler -> (ara sonuçlar, sonuç)). Integer tanımları (OpT0).
INT_TANIM = {
    "Add": (("X", "Y"), lambda x, y: ((x + y,), x + y)),
    "Sub": (("X", "Y"), lambda x, y: ((x - y,), x - y)),
    "Mul": (("X",), lambda x: ((x * 3,), x * 3)),
    "Neg": (("X",), lambda x: ((-x,), -x)),
    "Abs": (("X",), lambda x: ((abs(x),), abs(x))),
}

# cql-execution 3.3.2'nin double işlemleri (lib/elm/arithmetic.js): Add, Subtract, Multiply her düğümde sonucu
# overflowsOrUnderflows ile denetler; null işlenen null verir. Sum (lib/elm/aggregate.js) denetimsiz soldan sağa toplar.
def _dj(x):
    if x is None:
        return None
    if isinstance(x, float) and x.is_integer() and not (INT_MIN <= x <= INT_MAX):
        return None  # Number.isInteger -> isValidInteger
    if isinstance(x, float) and abs(x) > float(DEC_MAX):
        return None  # isValidDecimal
    return x


def _ek(a, b):
    return None if a is None or b is None else _dj(a + b)


def _cik(a, b):
    return None if a is None or b is None else _dj(a - b)


def _car(a, b):
    return None if a is None or b is None else _dj(a * b)


def _esit(a, b):
    return None if a is None or b is None else a == b


def _kucuk_esit(a, b):
    return None if a is None or b is None else a <= b


# Decimal tanımları (OpT0, OpT0b): (girdi adları, kesin hesap -> (ara sonuçlar, sonuç), cql-execution double hesabı).
DEC_TANIM = {
    "DecMix": (("R", "X"), lambda r, x: ((r + x,), r + x), lambda r, x: _ek(r, x)),
    "ToplamDeger": (("R",), lambda r: ((r + F01, r + F01 + F02), r + F01 + F02), lambda r: _ek(_ek(r, 0.1), 0.2)),
    "ToplamEsit": (("R",), lambda r: ((r + F01, r + F01 + F02, r + F03), r + F01 + F02 == r + F03),
                   lambda r: _esit(_ek(_ek(r, 0.1), 0.2), _ek(r, 0.3))),
    "FarkEsit": (("R",), lambda r: ((r + F02, r + F02 - r), r + F02 - r == F02),
                 lambda r: _esit(_cik(_ek(r, 0.2), r), 0.2)),
    "CarpimEsit": (("R",), lambda r: ((r * 3, r + r, r + r + r), r * 3 == r + r + r),
                   lambda r: _esit(_car(r, 3.0), _ek(_ek(r, r), r))),
    "ToplamSinir": (("R",), lambda r: ((r + F01, r + F01 + F02, r + F03), r + F01 + F02 <= r + F03),
                    lambda r: _kucuk_esit(_ek(_ek(r, 0.1), 0.2), _ek(r, 0.3))),
    "ToplamListe": (("R",), lambda r: ((r + F01, r + F01 + F01, r + F01 + F01 + F01, r + F03),
                                       r + F01 + F01 + F01 == r + F03),
                    lambda r: _esit(((r + 0.1) + 0.1) + 0.1, _ek(r, 0.3))),
}


def _ayni(m, e):
    if isinstance(e, bool) or isinstance(m, bool):
        return type(m) is type(e) and m == e
    if m is None or e is None:
        return m is None and e is None
    return float(m) == float(e)  # motor double'ı en kısa ondalık yazımla verir; float() aynı double'a döner


SURE_TANIM = {"DurH", "DurM", "DiffH", "SimdiFark"}  # OpT1


def sinifla(motor_adi):
    def f(ad, atama, z, z_hata, mj, m_hata, m, ctx):
        if z_hata or m_hata:
            return None
        kut = (ctx or {}).get("kutuphane")
        if kut == "OpT1":
            if (motor_adi == "cqf-js" and ad in SURE_TANIM and isinstance(z, int) and not isinstance(z, bool)
                    and _int_disi(z) and isinstance(m, int) and not isinstance(m, bool) and m == _sar(z)):
                return "SURE_TASMA_SARMA"
            return None
        if kut not in ("OpT0", "OpT0b"):
            return None
        if motor_adi == "cqf-js":
            if ad in INT_TANIM and z is None and isinstance(m, int) and not isinstance(m, bool):
                adlar, hesap = INT_TANIM[ad]
                xs = [_g(atama, a) for a in adlar]
                if None not in xs:
                    ara, sonuc = hesap(*xs)
                    if _int_disi(*ara) and m == _sar(sonuc):
                        return "INT_TASMA_SARMA"
            if ad in DEC_TANIM and z is None and m is not None:
                adlar, kesin, _ = DEC_TANIM[ad]
                xs = [_g(atama, a) for a in adlar]
                if None not in xs:
                    ara, sonuc = kesin(*[Fraction(x) for x in xs])
                    if _dec_disi(*ara) and (m == sonuc if isinstance(sonuc, bool) else
                                             (not isinstance(m, bool) and Fraction(m) == sonuc)):
                        return "DEC_TASMA_DENETIMSIZ"
            return None
        if motor_adi == "cql-execution" and ad in DEC_TANIM:
            adlar, _, dbl = DEC_TANIM[ad]
            xs = [_g(atama, a) for a in adlar]
            if None in xs:
                return None
            try:
                e = dbl(*[float(x) for x in xs])
            except OverflowError:
                return None
            if _ayni(m, e):
                return "FLOAT64_DECIMAL"
        return None
    return f


TB = chr(92)  # ters eğik çizgi


def dize_kacis(v):
    """cql-execution'ın StringLiteral dönüşümü (ters eğik çizgi + tırnak -> tırnak) girdi dizelerine uygulanır; değişmediyse None."""
    yeni, degisti = {}, False
    for a, x in v.items():
        if isinstance(x, str):
            y = x.replace(TB + "'", "'").replace(TB + '"', '"')
            degisti |= y != x
            yeni[a] = y
        else:
            yeni[a] = x
    return yeni if degisti else None
