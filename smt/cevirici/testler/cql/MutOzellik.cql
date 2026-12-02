library MutOzellik version '0.1.0'
// MutKarar için oyuncak özellik kataloğu (K1). İki sınıf:
//  - genel güvenlik (G*): null güvenliği, toplamlık, zaman sırası, tutarlılık; mantığın ayrıntısını yinelemez;
//  - yönerge eşiği (E*): yönergedeki sayısal eşiği ve zorunlu eylemi doğrudan kodlar.
// Klinik içerik yoktur.
include Girdi version '0.1.0' called G
include MutKarar version '0.1.0' called K

define "G1_NullGuvenli": G."X" is null implies K."Sinif" = 0
define "G2_Toplam": K."Sinif" is not null and K."Eylem" is not null
define "G3_ZamanSirasi": K."Zamaninda" implies G."T2" >= G."T1"
define "G4_PencereSiniri": K."Zamaninda" implies G."T2" <= G."T1" + 24 hours
define "G5_UygunPencerede": K."Uygun" implies K."Zamaninda"
define "G6_UygunTanimli": K."Uygun" is not null
// Öncül `is true` ile sarılır: X null iken `null implies false` null döner ve özellik yanlışlıkla ihlal edilir
// (ilk taslakta böyleydi). Katalog yazım kuralı: nullable öncül her zaman `is true` ile sarılır.
define "E1_YuksekEsik": (G."X" >= 10) is true implies K."Sinif" = 3
define "E2_YuksekEylem": K."Sinif" = 3 implies K."Eylem" = 'A'
