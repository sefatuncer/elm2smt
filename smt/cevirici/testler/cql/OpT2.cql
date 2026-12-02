library OpT2 version '0.1.0'
// Hata semantiği ve tembellik testleri: geçersiz aralık (Y > 5) hata üretir. Klinik içerik yok.
include Girdi version '0.1.0' called G
define "Ic": G."X" in Interval[G."Y", 5]
define "AndHata": G."B1" and (G."X" in Interval[G."Y", 5])
define "AndHataTers": (G."X" in Interval[G."Y", 5]) and G."B1"
define "OrHata": G."B1" or (G."X" in Interval[G."Y", 5])
define "ImpliesHata": G."B1" implies (G."X" in Interval[G."Y", 5])
define "IfHata": if G."B1" then (G."X" in Interval[G."Y", 5]) else false
define "CaseHata": case when G."B1" then start of Interval[G."Y", 5] else 0 end
define "CoalesceHata": Coalesce(G."X", start of Interval[G."Y", 5])
define "RefHata": if G."B1" then "Ic" else false
define "IsNullHata": (G."X" in Interval[G."Y", 5]) is null
// Message (Ek B): sonuç kaynaktır; koşul doğru ve önem 'Error' ise değerlendirme hata ile durur.
define "MesajHata": Message(G."X", G."B1", 'k', 'Error', 'ileti')
define "MesajUyari": Message(G."X", G."B1", 'k', 'Warning', 'ileti')
define "MesajOnemNull": Message(G."X", G."B1", 'k', null, 'ileti')
define "MesajDalda": if G."B1" then Message(G."X", true, 'k', 'Error', 'ileti') else G."X"
define "MesajSonraki": Message(G."X", G."X" > 3, 'k', 'Error', 'ileti') + 1
