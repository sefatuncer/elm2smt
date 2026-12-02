library OpT1 version '0.1.0'
// Operatör düzeyi çeviri testleri (T1: tam hassasiyetli zaman, süre, aralık). Klinik içerik yok.
include Girdi version '0.1.0' called G
parameter "Simdi" DateTime
define "TLt": G."T1" < G."T2"
define "TSameOrBefore": G."T1" same or before G."T2"
define "TSameHourOrBefore": G."T1" same hour or before G."T2"
define "TBeforeHour": G."T1" before hour of G."T2"
define "TPlus4h": G."T1" + 4 hours
define "TMinus30m": G."T1" - 30 minutes
define "TPlus2d": G."T1" + 2 days
define "DurH": hours between G."T1" and G."T2"
define "DurM": minutes between G."T1" and G."T2"
define "DiffH": difference in hours between G."T1" and G."T2"
define "Within24": G."T2" in Interval[G."T1", G."T1" + 24 hours]
define "WithinOpen": G."T2" in Interval(G."T1", G."T1" + 24 hours)
define "WithinHalf": G."T2" in Interval[G."T1", G."T1" + 24 hours)
define "Lit": G."T1" <= DateTime(2026, 1, 1, 12, 0, 0, 0, 0)
define "Kurtulus": G."T1" + 1 hour <= G."T2"
define "IntIn": G."X" in Interval[0, 9]
define "IntInOpenNull": G."X" in Interval(G."Y", 9]
define "Start1": start of Interval[G."X", G."Y"]
define "EndT": end of Interval[G."T1", G."T2")
define "SimdiFark": hours between G."T1" and "Simdi"
define "AgeLike": G."T1" before "Simdi"
define "IkiSinirVeri": G."T2" in Interval[G."T1", G."T2"]
define "TekNullKapali": G."T2" in Interval[G."T1", null]
define "TekNullAcik": G."T2" in Interval[G."T1", null)
define "IntTekNull": G."X" in Interval[G."Y", 10]
define "IntIkiAcik": G."X" in Interval(G."Y", 10)
define "EndAcikNull": end of Interval[G."X", null)
define "AyniSaat": G."T1" same hour as G."T2"
define "SonraGun": G."T1" after day of G."T2"
define "SonSaatte": G."T1" in Interval[G."T2" - 1 hour, G."T2"]
