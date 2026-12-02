library OpFhir version '0.1.0'
// FHIR tip soyutlamasının çeviri doğrulaması: FHIR R4 alanlarına doğrudan erişen oyuncak kütüphane.
// Klinik içerik yoktur; kodlar örnek bir kod sisteminden gelir. Veri tanımları (Retrieve) serbest değişkenle
// soyutlanır; öteki tanımlar FHIR alanları üzerinden çevrilir ve fhir_dogrulama.py ile motorla karşılaştırılır.
using FHIR version '4.0.1'
include FHIRHelpers version '4.0.1'

codesystem "S": 'http://example.org/elm2smt'
code "X": 'x' from "S"
code "Y": 'y' from "S"

context Patient

define "Gozlemler": [Observation]
define "Islemler": [Procedure]
define "Karsilasmalar": [Encounter]
define "Tanilar": [Condition]
define "Asilar": [Immunization]

// İlkel alanlar ve örtük FHIRHelpers.ToString
define "F01 Final Var": exists ("Gozlemler" O where O.status = 'final')
define "F02 Final Sayisi": Count("Gozlemler" O where O.status in { 'final', 'amended' })
define "F03 Ilk Durum": First("Gozlemler" O return O.status.value)
define "F04 Durum Null": exists ("Gozlemler" O where O.status is null)

// İç içe sınıflar, liste alanları, bulunmayan liste (null) ve ToCode
define "F05 Kodlu X": exists ("Gozlemler" O where exists (O.code.coding C where C ~ "X"))
define "F06 Kod Metni": First("Gozlemler" O where O.code.text is not null return O.code.text.value)
define "F07 Coding Null": exists ("Gozlemler" O where O.code.coding is null)
define "F08 Coding Sayisi": Count(First("Gozlemler").code.coding)
define "F09 Ilk Kod": First("Gozlemler" O return First(O.code.coding).code.value)
define "F10 Kodsuz Coding": exists ("Gozlemler" O where exists (O.code.coding C where C.code is null))
define "F11 Sistem ve Kod": exists ("Gozlemler" O where exists (O.code.coding C
  where C.system = 'http://example.org/elm2smt' and C.code = 'y'))
define "F12 Kod Denk Degil": exists ("Gozlemler" O where exists (O.code.coding C where not (C ~ "Y")))

// Seçim tipleri (As, Is)
define "F13 Tamsayi Deger": First("Gozlemler" O where O.value is FHIR.integer return (O.value as FHIR.integer).value)
define "F14 Esik": exists ("Gozlemler" O where (O.value as FHIR.integer) > 5)
define "F15 Boolean Deger": exists ("Gozlemler" O where (O.value as FHIR.boolean) = true)
define "F16 Dize Deger": First("Gozlemler" O return (O.value as FHIR.string).value)
define "F17 Deger Null": Count("Gozlemler" O where O.value is null)
define "F18 Kavram Deger": exists ("Gozlemler" O where exists (((O.value as FHIR.CodeableConcept).coding) C where C ~ "Y"))

// Zaman alanları
define "F19 Islem Zamani": First("Islemler" P where P.performed is FHIR.dateTime return (P.performed as FHIR.dateTime).value)
define "F20 Sonra": exists ("Islemler" P where (P.performed as FHIR.dateTime) after @2024-01-01T00:00:00.000Z)
define "F21 Donem Sirasi": exists ("Karsilasmalar" E where E.period.start before E.period."end")
define "F22 Islem Donemi": exists ("Islemler" P
  where (P.performed as FHIR.Period).start same or before (P.performed as FHIR.Period)."end")

// İç içe sınıflarda null yayılımı
define "F23 Taburcu Kodu Yok": exists ("Karsilasmalar" E where E.hospitalization.dischargeDisposition.coding is null)
define "F24 Taburcu X": exists ("Karsilasmalar" E where exists (E.hospitalization.dischargeDisposition.coding C where C ~ "X"))
define "F25 Durum Dalli": First("Karsilasmalar" E
  return if E.status = 'finished' then 1 else if E.status is null then 0 else -1)

// Tekil seçim (çalışma zamanı hatası koşulu), Coalesce, birden çok kaynak
define "F26 Tekil Baslangic": singleton from ("Tanilar" C where C.onset is FHIR.dateTime return (C.onset as FHIR.dateTime).value)
define "F27 Aktif": exists ("Tanilar" C where exists (C.clinicalStatus.coding K where K.code = 'active'))
define "F28 Coalesce": Coalesce((First("Tanilar").onset as FHIR.string).value, 'yok')
define "F29 Toplam": Count("Gozlemler") + Count("Islemler")
define "F30 Iki Kaynak": exists ("Gozlemler" O where O.status = 'final') and not exists ("Tanilar")
define "F31 Yorum Sayisi": Count(First("Gozlemler").interpretation)

// ToCode sonucunun alanları ve null kod/sistemli Code denkliği
define "F32 ToCode Kodu": First("Gozlemler" O return FHIRHelpers.ToCode(First(O.code.coding)).code)
define "F33 ToCode Sistemi": First("Gozlemler" O return FHIRHelpers.ToCode(First(O.code.coding)).system)
define "F34 Ilk Codinge Denk": Count("Gozlemler" O
  where exists (O.code.coding C where FHIRHelpers.ToCode(C) ~ FHIRHelpers.ToCode(First(O.code.coding))))
// FHIR sınıf değerlerinin denkliği alt küme dışıdır; çevirici bu tanımı soyutlar, düzenek alt küme dışı sayar
define "F35 Sinif Denkligi": Count("Gozlemler" O where exists (O.code.coding C where C ~ First(O.code.coding)))

// FHIR date alanı (örtük FHIRHelpers.ToDate), tarih karşılaştırması, DateFrom, takvim süresi, yaş ve ekleme
define "F36 Son Kullanma": First("Asilar" I where I.expirationDate is not null return I.expirationDate.value)
define "F37 Son Kullanma Sonra": exists ("Asilar" I where I.expirationDate after @2024-01-01)
define "F38 Ay Farki": First("Asilar" I where I.occurrence is FHIR.dateTime
  return months between (date from (I.occurrence as FHIR.dateTime).value) and I.expirationDate)
define "F39 Yas": First("Asilar" I return CalculateAgeInYearsAt(I.expirationDate, @2026-01-01))
define "F40 Bir Ay Sonra": First("Asilar" I return I.expirationDate + 1 month)

// Seçim tipinde Is/As. Seçim tipli parametre argümanın seçim tipini kapsadığında CQL çeviricisi dönüşüm eklemez;
// fonksiyon satır içine alınınca parametrenin bazı seçenekleri argümanda bulunmaz.
// - İlişkisiz hedef: Immunization.occurrence (dateTime | string) için `is Period` hep yanlış, `as Period` null;
//   ölü dal (ToInterval(Period), alt küme dışı) çevrilmez.
// - Üst sınıf hedef: Condition.onset seçeneği Age, Quantity'den türer.
// - Alt sınıf hedef: Observation.value seçeneği Quantity, Age onun alt sınıfı; sonuç çalışma zamanı tipine bağlı
//   (beklenen ret).
// - Farklı tipli case dalları: çevirici dalları As ile ortak seçim tipine getirir.
define function "PeriodMu"(c Choice<FHIR.dateTime, FHIR.string, FHIR.Period>): c is FHIR.Period
define function "PeriodBaslangici"(c Choice<FHIR.dateTime, FHIR.string, FHIR.Period>): (c as FHIR.Period).start.value
define function "Baslangic"(c Choice<FHIR.dateTime, FHIR.string, FHIR.Period>):
  case
    when c is FHIR.Period then start of FHIRHelpers.ToInterval(c as FHIR.Period)
    when c is FHIR.dateTime then (c as FHIR.dateTime).value
    else null
  end
define function "QuantityMi"(c Choice<FHIR.dateTime, FHIR.Age, FHIR.Period, FHIR.Range, FHIR.string, FHIR.Quantity>):
  c is FHIR.Quantity
define function "QuantityDegeri"(c Choice<FHIR.dateTime, FHIR.Age, FHIR.Period, FHIR.Range, FHIR.string, FHIR.Quantity>):
  (c as FHIR.Quantity).value.value
define function "AgeMi"(c Choice<FHIR.Quantity, FHIR.CodeableConcept, FHIR.string, FHIR.boolean, FHIR.integer,
  FHIR.Range, FHIR.Ratio, FHIR.SampledData, FHIR.time, FHIR.dateTime, FHIR.Period, FHIR.Age>): c is FHIR.Age

define "F41 Asi Period Mu": First("Asilar" I return "PeriodMu"(I.occurrence))
define "F42 Asi Period Baslangici": First("Asilar" I return "PeriodBaslangici"(I.occurrence))
define "F43 Olu Dal": First("Asilar" I return "Baslangic"(I.occurrence))
define "F44 Baslangic Quantity Mi": exists ("Tanilar" C where "QuantityMi"(C.onset))
define "F45 Baslangic Quantity Degeri": First("Tanilar" C where "QuantityMi"(C.onset) return "QuantityDegeri"(C.onset))
define "F46 Deger Age Mi": exists ("Gozlemler" O where "AgeMi"(O.value))
define function "Karisik"(O FHIR.Observation):
  if O.status = 'final' then O.status.value
  else if O.status = 'amended' then Count(O.interpretation) > 0
  else null
define "F47 Karisik Dallar Is": First("Gozlemler" O return "Karisik"(O) is System.Boolean)
define "F48 Karisik Dallar As": First("Gozlemler" O return "Karisik"(O) as System.String)

// Aşırı yüklenmiş fonksiyonlar: çağrı ELM imzasıyla (FunctionRef.signature) doğru tanıma bağlanmalı. Tanım sırası
// bilinçli: yalnız ad ve argüman sayısıyla eşleyen bir çözümleme ilk tanımı seçer. Argümanlar null olamaz ve
// Integer/Decimal çifti yok: cql-execution aşırı yüklemeyi imzayla değil çalışma zamanı değeriyle çözer, null
// argümanda ve Integer/Decimal ayrımında yanlış tanımı seçer (D14; ayrı yeniden üretimle belgelendi).
define function "Olcu"(x String): Length(x)
define function "Olcu"(x Integer): x * 2
define fluent function "Kaynagi"(r FHIR.Reference, p FHIR.Patient): r.reference.value = 'Patient/' + p.id.value
define fluent function "Kaynagi"(r FHIR.Reference, s String): r.reference.value = s
define "F49 Asiri Yukleme": "Olcu"(Count("Gozlemler")) + "Olcu"(Coalesce(First("Gozlemler").status.value, 'yok'))
define "F50 Akici Asiri Yukleme": exists ("Gozlemler" O where O.encounter.Kaynagi('Encounter/e1'))
