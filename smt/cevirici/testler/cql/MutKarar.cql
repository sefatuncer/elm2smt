library MutKarar version '0.1.0'
// Mutasyon analizi için oyuncak karar mantığı. Klinik içerik yoktur: eşikler, sınıflar ve
// eylem adları soyuttur. Yapı, yol mantığında beklenen desenleri taklit eder: null ile korunmuş
// sınıflama, eşikli dallanma, zaman penceresi ve bileşik uygunluk.
include Girdi version '0.1.0' called G

// Zaman penceresi: T2, T1'den sonraki 24 saat içinde (iki uç da kapalı).
define "Zamaninda": G."T1" is not null and G."T2" is not null
  and G."T2" in Interval[G."T1", G."T1" + 24 hours]

// Sınıf: X bilinmiyorsa 0 (en sıkı yol), sonra eşiklere göre 3 / 2 / 1.
define "Sinif": case
  when G."X" is null then 0
  when G."X" >= 10 then 3
  when G."X" >= 4 then 2
  else 1
end

// Eylem: 0 ve 3 sınıfında A; aksi halde B1'e göre B ya da C.
define "Eylem": if "Sinif" = 0 or "Sinif" = 3 then 'A'
  else if G."B1" is true then 'B'
  else 'C'

// Uygunluk: pencere içinde ve (B2 ya da Y > 2). İlk taslakta `is true` yoktu: Y null iken Uygun null
// dönüyordu; G6 özelliği bunu yakaladı (mutasyon analizinden önce düzeltildi).
define "Uygun": "Zamaninda" and ((G."B2" is true or G."Y" > 2) is true)
