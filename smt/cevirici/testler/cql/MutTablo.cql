library MutTablo version '0.1.0'
// MutKarar'ın karar tablosu biçiminde bağımsız yazımı (K2 referansı). Satırlar sıralıdır, ilk eşleşen
// satır geçerlidir. Klinik içerik yoktur.
include Girdi version '0.1.0' called G

define "Zamaninda": G."T1" is not null and G."T2" is not null
  and G."T2" >= G."T1" and G."T2" <= G."T1" + 24 hours

define "Sinif": case
  when G."X" is null then 0
  when G."X" < 4 then 1
  when G."X" < 10 then 2
  else 3
end

define "Eylem": case
  when "Sinif" in { 0, 3 } then 'A'
  when G."B1" is true then 'B'
  else 'C'
end

define "Uygun": case
  when not "Zamaninda" then false
  when G."B2" is true then true
  when G."Y" > 2 then true
  else false
end
