library OpT5 version '0.1.0'
// Operatör düzeyi çeviri testleri: Date, tarih aritmetiği, süre/fark, yaş, Today, DateTime takvim işlemleri.
// Klinik içerik yok.
include GirdiT version '0.1.0' called G

// karşılaştırma
define "DLt": G."D1" < G."D2"
define "DEq": G."D1" = G."D2"
define "DEquiv": G."D1" ~ G."D2"
define "DSameMonth": G."D1" same month as G."D2"
define "DSameYearOrBefore": G."D1" same year or before G."D2"
define "DBeforeMonth": G."D1" before month of G."D2"
define "DAfterDay": G."D1" after day of G."D2"
define "DLit": G."D1" <= @2024-02-29

// aritmetik (ayda gün yoksa ayın son günü)
define "DPlus1Mo": G."D1" + 1 month
define "DPlus1Y": G."D1" + 1 year
define "DMinus13Mo": G."D1" - 13 months
define "DPlus2Wk": G."D1" + 2 weeks
define "DPlus10D": G."D1" + 10 days
define "DPred": predecessor of G."D1"
define "DSucc": successor of G."D1"
define "DTasma": @9999-12-31 + 1 day
define "DTasmaAlt": @0001-01-01 - 1 day
define "DTasmaYil": @9999-06-30 + 1 year
define "DateCtor": Date(2024, 2, 29)
define "DateCtorGecersiz": Date(2023, 2, 29)

// süre ve fark
define "DurY": years between G."D1" and G."D2"
define "DurMo": months between G."D1" and G."D2"
define "DurWk": weeks between G."D1" and G."D2"
define "DurD": days between G."D1" and G."D2"
define "DiffY": difference in years between G."D1" and G."D2"
define "DiffMo": difference in months between G."D1" and G."D2"
define "DiffWk": difference in weeks between G."D1" and G."D2"
define "DiffD": difference in days between G."D1" and G."D2"

// yaş
define "AgeY": CalculateAgeInYearsAt(G."D1", G."D2")
define "AgeMo": CalculateAgeInMonthsAt(G."D1", G."D2")
define "AgeWk": CalculateAgeInWeeksAt(G."D1", G."D2")
define "AgeD": CalculateAgeInDaysAt(G."D1", G."D2")
define "AgeYToday": CalculateAgeInYears(G."D1")
define "AgeLit": CalculateAgeInYearsAt(@2000-02-29, G."D1")

// Today ve DateTime -> Date
define "Bugun": Today()
define "BugunFark": days between G."D1" and Today()
define "SonBirAy": G."D1" in Interval[Today() - 1 month, Today()]
define "TarihFrom": date from G."T1"
define "TarihFromEsit": (date from G."T1") = G."D1"
define "ToDateT": ToDate(G."T1")

// aralık, liste, koşul
define "DIn": G."D2" in Interval[G."D1", G."D1" + 1 month]
define "DInOpen": G."D2" in Interval(G."D1", G."D1" + 1 month)
define "DStartOpen": start of Interval(G."D1", G."D2"]
define "DMax": Max({ G."D1", G."D2" })
define "DCoalesce": Coalesce(G."D1", G."D2")
define "DIf": if G."I" > 0 then G."D1" else G."D2"

// DateTime takvim işlemleri (gün ve üstü; değerlendirme saat dilimi UTC)
define "DTPlusMo": G."T1" + 1 month
define "DTMinusY": G."T1" - 1 year
define "DTDurMo": months between G."T1" and Now()
define "DTDurY": years between G."T1" and Now()
define "DTDiffWk": difference in weeks between G."T1" and Now()
define "DTDiffD": difference in days between G."T1" and Now()
define "DTDiffMo": difference in months between G."T1" and Now()
define "DTSameMonth": G."T1" same month as Now()
define "DTSameDayOrBefore": G."T1" same day or before Now()
define "DTAgeY": CalculateAgeInYearsAt(G."T1", Now())
define "DTAgeMoNow": CalculateAgeInMonths(G."T1")

// bilinçli olarak alt küme dışı: Date-DateTime karışımı (kısmi hassasiyetli DateTime) ve ofsetli literal
define "KarisikDisi": G."D1" < G."T1"
define "OfsetliDisi": date from @2024-01-01T23:30:00.000+03:00
