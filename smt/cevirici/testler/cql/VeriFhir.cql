library VeriFhir version '0.1.0'
// Oyuncak FHIR veri katmanı: Girdi stub kütüphanesiyle aynı arayüzü (X, Y, R, B1, B2, T1, T2) FHIR R4
// kaynaklarından üretir. Klinik içerik yoktur; kodlar örnek bir kod sisteminden gelir.
// FHIRHelpers kullanılmaz: ilkel değerlere `.value` ile erişilir (Blaze yalnız FHIRHelpers içerir, burada
// ona da gerek kalmaz).
// Karşı örnekten Bundle üretiminin eşlemesi: VeriFhir.esleme.json.
using FHIR version '4.0.1'

context Patient

define function "Kodlu"(K FHIR.CodeableConcept, kod System.String):
  exists (K.coding C where C.system.value = 'http://example.org/elm2smt' and C.code.value = kod)

define "X": First([Observation] O where "Kodlu"(O.code, 'x') return (O.value as FHIR.integer).value)
define "Y": First([Observation] O where "Kodlu"(O.code, 'y') return (O.value as FHIR.integer).value)
define "R": First([Observation] O where "Kodlu"(O.code, 'r') return (O.value as FHIR.Quantity).value.value)
// B1 null olabilir (gözlem yoksa); B2 bir varlık sorgusudur ve hiçbir zaman null olmaz.
define "B1": First([Observation] O where "Kodlu"(O.code, 'b1') return (O.value as FHIR.boolean).value)
define "B2": exists ([Condition] C where "Kodlu"(C.code, 'b2'))
define "T1": First([Procedure] P where "Kodlu"(P.code, 't1') return (P.performed as FHIR.dateTime).value)
define "T2": First([Procedure] P where "Kodlu"(P.code, 't2') return (P.performed as FHIR.dateTime).value)
