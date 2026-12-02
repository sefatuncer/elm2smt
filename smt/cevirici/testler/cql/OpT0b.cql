library OpT0b version '0.1.0'
// Decimal temsili: aritmetik sonucunun bir karşılaştırmayı belirlediği tanımlar. Klinik içerik yok.
// Spesifikasyon (Ek B, Decimal): en az 28 basamak duyarlık, 8 basamak ölçek. İkili kayan noktalı (IEEE 754 double)
// temsil 0.1 gibi değerleri tam tutamaz; birikim hatası eşitlik ve sınır karşılaştırmalarını değiştirebilir.
include Girdi version '0.1.0' called G
define "SabitToplamEsit": 0.1 + 0.2 = 0.3
define "ToplamEsit": G."R" + 0.1 + 0.2 = G."R" + 0.3
define "FarkEsit": (G."R" + 0.2) - G."R" = 0.2
define "CarpimEsit": G."R" * 3 = G."R" + G."R" + G."R"
define "ToplamSinir": G."R" + 0.1 + 0.2 <= G."R" + 0.3
define "ToplamListe": Sum({G."R", 0.1, 0.1, 0.1}) = G."R" + 0.3
define "ToplamDeger": G."R" + 0.1 + 0.2
