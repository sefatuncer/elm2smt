library OpT4 version '0.1.0'
// Dize işlemleri (v0.2) için operatör testleri. Klinik içerik yok.
// Tam modellenenler değerle, yorumlanmamış fonksiyonlar (Upper, Lower, Matches, Decimal ToString)
// "çeviri motorun değerine izin veriyor mu" ölçütüyle sınanır.
include GirdiS version '0.1.0' called G

define "Birles": G."S1" + G."S2"
define "BirlesAmp": G."S1" & G."S2"
define "BirlesLit": 'x' + G."S1" + 'y'
define "Uzunluk": Length(G."S1")
define "UzunlukNull": Length(null as String)
define "Indeks": G."S1"[G."I"]
define "IndeksUzunlukta": 'abc'[3]
define "Baslar": StartsWith(G."S1", G."S2")
define "Biter": EndsWith(G."S1", G."S2")
define "Konum": PositionOf(G."S2", G."S1")
define "SonKonum": LastPositionOf(G."S2", G."S1")
define "Alt": Substring(G."S1", G."I")
define "AltUzun": Substring(G."S1", G."I", 2)
define "AltUzunDegisken": Substring(G."S1", 0, G."I")
define "AltUzunlukta": Substring('abc', 3)
define "Birlestir": Combine({ G."S1", G."S2" }, ',')
define "BirlestirAyiricisiz": Combine({ G."S1", G."S2" })
define "BirlestirAyiriciDegisken": Combine({ G."S1", 'b' }, G."S2")
define "BirlestirHepsiNull": Combine({ G."S1", G."S1" })
define "BirlestirBos": Combine(List<String>{ })
define "MetinInt": ToString(G."I")
define "MetinBool": ToString(G."B")
define "MetinIntUzunluk": Length(ToString(G."I"))
define "Esit": G."S1" = G."S2"
define "EsitMetin": ToString(G."I") = G."S1"
define "UstNull": Upper(G."S1") is null
define "UstEsit": Upper(G."S1") = Upper(G."S2")
define "Ust": Upper(G."S1")
define "Alt2": Lower(G."S1")
define "Eslesir": Matches(G."S1", 'a.*')
define "MetinDec": ToString(G."R")
