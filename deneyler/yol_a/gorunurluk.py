"""Motor ayrışmalarının (D1–D20) resmi cql-tests takımında görünürlüğü.

Soru: Resmi uyum takımı, SMT modeliyle bulunan ayrışmaları zaten açığa çıkarıyor mu?
Bir ayrışma "görünür" sayılır: etkilenen motor, o ayrışmanın nedeni olan en az bir resmi testte kalıyorsa.

Girdi: smt/cevirici/testler/cql_tests_uyum.json (cql_tests_uyum.py çıktısı; iki motor bütün takımda koşulmuş).
Eşleme elle yapılmıştır: her ayrışma için, kalışı o ayrışmayla açıklanan testler adlarıyla yazılır; ilgili testler
düzenli ifadeyle listelenir ki kalmayan ilgili testler de görülsün (görünmezliğin kanıtı).
Kullanım (smt/ dizininden): .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/gorunurluk.py
"""
import json
import re
from pathlib import Path

KOK = Path(__file__).resolve().parents[2]
VERI = KOK / "smt" / "cevirici" / "testler" / "cql_tests_uyum.json"

# (ayrışma, etkilenen motor alanı, ilgili testleri bulan desen, kalışı bu ayrışmayla açıklanan testler)
AYRISMALAR = [
    ("D1", "cqf", r"Interval\s*[\[\(]\s*null\s*(as \w+)?\s*,\s*null",
     ["TestIntegerInMaxIntervalTrue", "TestIntegerInUnknownIntervalNull", "TestMaxIntervalOverlapsTrue"]),
    ("D2", "cqljs", r"Interval\s*\[\s*\d+\s*,\s*\d+\s*\)|InvalidInteger", ["InvalidIntegerIntervalA"]),
    ("D3", "cqljs", r"Interval\s*[\[\(]\s*null\s*(as \w+)?\s*,\s*null",
     ["TestMaxIntervalEndsFalse", "TestMaxIntervalStartsFalse", "TestPointFromMaxIntervalError"]),
    ("D4", "cqljs", r"\bin\s+Interval\s*\(\s*null", []),
    ("D5", "cqljs", r"properly included in|properly includes|ProperIn|ProperContains",
     ["TimeProperInTrue", "TimeProperInFalse", "TimeProperContainsTrue", "TimeProperContainsFalse"]),
    ("D6", "cqf+cqljs", r"\bLength\s*\(", []),
    ("D7", "cqf", r"LastPositionOf", ["LastPositionOfEmptyIsStringLength15"]),
    ("D8", "cqf", r"Combine\s*\(", ["CombineWithNulls", "CombineNullSeparator"]),
    ("D9", "cqljs", r"Combine\s*\(", ["CombineNullSeparator"]),
    ("D10", "cqf", r"(years|months) between|CalculateAgeIn(Years|Months)", []),
    ("D11", "cqf", r"difference in weeks|weeks between", []),
    ("D12", "cqljs", r"Invalid(Years|Months|Days)|@9999|@0001", ["DateTimeAddInvalidYears", "DateTimeSubtractInvalidYears"]),
    ("D13", "cqljs", r"Date(Time)?\s*\(\s*\d{4}\s*,\s*\d+\s*,\s*\d+", []),
    ("D14", "cqljs", r"(?!)", []),  # takım yalnız ifade içerir; kullanıcı tanımlı aşırı yükleme yazılamaz
    ("D15", "cqljs", r"\bMessage\s*\(", ["TestMessageError"]),
    # D16 (1 Ara 2026; decimal_temsil.py): 3.3.2'de Decimal IEEE 754 double. İlgili: iki Decimal literalli aritmetik
    # ya da Decimal listesinde Sum/Avg. Kalan testlerin hiçbirinde motor değeri kayan nokta artığı taşımıyor.
    ("D16", "cqljs", r"\d\.\d+\s*[-+*/]\s*-?\d+\.\d|\b(Sum|Avg)\s*\(\s*\{\s*-?\d+\.\d", []),
    # D17–D20 (5 Ara 2026; girdi kaynağı deneyi, girdi_ablasyonu.py). D17: cqf-js beş Integer taşma testinin beşinde
    # sarıyor (cql-execution 3.3.2'nin Abs ve Negate taşmaları ayrı bir davranış, katalogda değil). D18: takımdaki büyük Decimal
    # testleri yalnız aralık dışı literali sınıyor; aralık içi işlenenlerle taşan işlem yok. D19: süre ve fark testlerinin
    # hepsi Integer aralığında. D20: tırnak kaçışlı testlerin hiçbirinin değerinde ters eğik çizgi + tırnak yok.
    ("D17", "cqf", r"(maximum|minimum) Integer",
     ["AddIntegerOverflow", "SubtractIntegerOverflow", "MultiplyIntegerOverflow", "AbsMinIntegerOverflow",
      "NegateMinIntegerOverflow"]),
    ("D18", "cqf", r"(maximum|minimum) Decimal|\d{15,}\.\d", []),
    ("D19", "cqf", r"(milliseconds|seconds|minutes) between|difference in (milliseconds|seconds|minutes)", []),
    ("D20", "cqljs", r"\\['\"]", []),
]


def main():
    k = json.load(open(VERI, encoding="utf-8"))["kayitlar"]
    ad = {x["ad"]: x for x in k}
    print(f"Takım: {len(k)} test. Kalan: cqf-js {sum(x['cqf'] != 'gecti' for x in k)}, "
          f"cql-execution {sum(x['cqljs'] != 'gecti' for x in k)}\n")
    print("| Ayrışma | Motor | İlgili test | Ayrışmayı açığa çıkaran test | Görünür mü |")
    print("|---|---|---:|---|---|")
    gorunur = 0
    for d, motor, desen, aciklayan in AYRISMALAR:
        ilgili = [x for x in k if re.search(desen, x["ifade"] or "", re.I) or re.search(desen, x["ad"], re.I)]
        dogru = []
        for n in aciklayan:
            x = ad[n]
            alanlar = ["cqf", "cqljs"] if motor == "cqf+cqljs" else [motor]
            assert any(x[a] != "gecti" for a in alanlar), (d, n, "motor bu testte kalmıyor")
            dogru.append(n)
        gorunur += bool(dogru)
        print(f"| {d} | {motor} | {len(ilgili)} | {', '.join(dogru) or '—'} | {'evet' if dogru else '**hayır**'} |")
    print(f"\nGörünür: {gorunur}/{len(AYRISMALAR)}")


if __name__ == "__main__":
    main()
