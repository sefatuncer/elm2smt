library OpOzellik version '0.1.0'
// Kanıt arayüzü için oyuncak özellikler (klinik içerik yok).
include Girdi version '0.1.0' called G
include OpT0 version '0.1.0' called A
include OpT1 version '0.1.0' called B

// Eksik referans zamanı pencere denetimini doğru yapmamalı.
define "Q1_PencereNullGuvenli": not (G."T1" is null and B."Within24" is true)
// Korumalı yazım: aynı denetim, T1 null iken yanlış döner.
define "Within24Korumali": G."T1" is not null and G."T2" in Interval[G."T1", G."T1" + 24 hours]
define "Q2_KorumaliNullGuvenli": not (G."T1" is null and "Within24Korumali" is true)
// Veriden kurulan aralık geçersiz olabilir (T1 > T2): çalışma zamanı hatası.
define "Q3_HatasizAralik": B."IkiSinirVeri" is not null or B."IkiSinirVeri" is null
// Case1 eşik kayması: tablo sürümü ile karşılaştırma (K2) için alternatif yazım.
define "Case1Kaymis": case when G."X" < 3 then 0 when G."X" <= 6 then 1 when G."X" <= 8 then 2 else 3 end
define "Case1Ayni": if G."X" <= 3 then 0 else if G."X" <= 6 then 1 else if G."X" <= 8 then 2 else 3
