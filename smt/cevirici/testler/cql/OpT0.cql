library OpT0 version '0.1.0'
// Operatör düzeyi çeviri testleri (T0: mantık, null, aritmetik). Klinik içerik yok.
include Girdi version '0.1.0' called G
define "And": G."B1" and G."B2"
define "Or": G."B1" or G."B2"
define "Not": not G."B1"
define "Implies": G."B1" implies G."B2"
define "Xor": G."B1" xor G."B2"
define "Lt": G."X" < G."Y"
define "Le": G."X" <= G."Y"
define "Eq": G."X" = G."Y"
define "Equiv": G."X" ~ G."Y"
define "Ne": G."X" != G."Y"
define "Add": G."X" + G."Y"
define "Sub": G."X" - G."Y"
define "Mul": G."X" * 3
define "Neg": -G."X"
define "Abs": Abs(G."X")
define "IsNullX": G."X" is null
define "IsTrueB": G."B1" is true
define "IsFalseB": G."B1" is false
define "Coal": Coalesce(G."X", G."Y", 0)
define "If1": if G."X" >= 10 then 1 else 0
define "Case1": case when G."X" <= 3 then 0 when G."X" <= 6 then 1 when G."X" <= 8 then 2 else 3 end
define "Case2": case G."X" when 1 then 'a' when 2 then 'b' else 'c' end
define "Between": G."X" between 5 and 10
define "DecLt": G."R" < 2.5
define "DecMix": G."R" + G."X"
define "Max2": Max({ G."X", G."Y" })
define "InList": G."X" in { 1, 2, 3 }
