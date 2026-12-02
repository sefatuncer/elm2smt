library OpT3 version '0.1.0'
// Operatör düzeyi çeviri testleri (T2: demet, liste işlemleri, Code, değer kümesi; T3: tek kaynaklı
// sorgu; v1 aralık ilişkileri). Klinik içerik yok; kod sistemleri ve değer kümesi örnek URL'lerdir.
include Girdi3 version '0.1.0' called G

codesystem "CS1": 'http://example.org/cs1'
codesystem "CS2": 'http://example.org/cs2'
valueset "VS": 'http://example.org/vs1'
code "KodA": 'a' from "CS1"
code "KodB2": 'b' from "CS2"

// ---- Integer listesi (null eleman içerebilir) ----
define "LVar": exists G."L"
define "LSay": Count(G."L")
define "LUzunluk": Length(G."L")
define "LIlk": First(G."L")
define "LSon": Last(G."L")
define "LIndeks1": G."L"[1]
define "LIndeksX": G."L"[G."X"]
define "LIcinde": G."X" in G."L"
define "LNullIcinde": (null as Integer) in G."L"
define "LIceriyor": G."L" contains G."Y"
define "LMaks": Max(G."L")
define "LMin": Min(G."L")
define "LCoalesce": Coalesce(G."L")
define "LTekil": singleton from G."L"
define "LAyrik": (G."L") E return E
define "LHepsi": (G."L") E return all E
define "LFiltre": (G."L") E where E > G."X"
define "LFiltreSay": Count((G."L") E where E > G."X" return all E)

// ---- Demet listesi (sorgular) ----
define "OVar": exists (G."Olcumler")
define "OSay": Count(G."Olcumler")
define "OYuksekDegerler": (G."Olcumler") O where O.deger > 5 return O.deger
define "OYuksekHepsi": (G."Olcumler") O where O.deger > 5 return all O.deger
define "OYuksekVar": exists ((G."Olcumler") O where O.deger > 5)
define "OYuksekSay": Count((G."Olcumler") O where O.deger > 5)
define "OIlkDeger": First(G."Olcumler").deger
define "OSonZaman": Last(G."Olcumler").zaman
define "OPencerede": exists ((G."Olcumler") O where O.zaman in Interval[G."T1", G."T1" + 24 hours])
define "OPencereSay": Count((G."Olcumler") O where O.zaman in Interval[G."T1", G."T1" + 24 hours] return all O.zaman)
define "OMaksDeger": Max((G."Olcumler") O return O.deger)
define "OMinZaman": Min((G."Olcumler") O return all O.zaman)
define "OTekYuksek": (singleton from ((G."Olcumler") O where O.deger > 8)).deger
define "ODemetler": (G."Olcumler") O where O.deger is not null return Tuple { d: O.deger, gec: O.zaman > G."T1" }
define "ONullDeger": exists ((G."Olcumler") O where O.deger is null)

// ---- Code ve değer kümesi ----
define "KEsdegerA": G."K" ~ "KodA"
define "KEsdegerB2": G."K" ~ "KodB2"
define "KNull": G."K" is null
define "KDegerKumesinde": G."K" in "VS"
define "OKodA": exists ((G."Olcumler") O where O.kod ~ "KodA")
define "OKodVS": exists ((G."Olcumler") O where O.kod in "VS")
define "OKodVSDeger": (G."Olcumler") O where O.kod in "VS" return all O.deger

// ---- Demet ----
define "Demet": Tuple { a: G."X", b: First(G."L") }
define "DemetAlan": Tuple { a: G."X", b: 2 }.a

// ---- Aralık ilişkileri (geçerli aralıklar: başlangıç + pozitif süre) ----
define "IOrtusur": Interval[G."T1", G."T1" + 2 hours] overlaps Interval[G."T2", G."T2" + 1 hour]
define "IOnce": Interval[G."T1", G."T1" + 2 hours] before Interval[G."T2", G."T2" + 1 hour]
define "ISonra": Interval[G."T1", G."T1" + 2 hours] after Interval[G."T2", G."T2" + 1 hour]
define "IBulusur": Interval[G."X", G."X" + 2] meets Interval[G."Y", G."Y" + 3]
define "IBulusurOnce": Interval[G."X", G."X" + 2] meets before Interval[G."Y", G."Y" + 3]
define "IBaslar": Interval[G."X", G."X" + 2] starts Interval[G."Y", G."Y" + 3]
define "IBiter": Interval[G."X", G."X" + 2] ends Interval[G."Y", G."Y" + 3]
define "IIcinde": Interval[G."X", G."X" + 2] included in Interval[0, 10]
define "ITamIcinde": Interval[G."X", G."X" + 2] properly included in Interval[G."Y", G."Y" + 3]
define "IKapsar": Interval[0, 10] includes Interval[G."X", G."X" + 2]
define "IEsit": Interval[G."X", G."X" + 2] = Interval[G."Y", G."Y" + 2]
define "INoktaTam": G."X" properly included in Interval[G."Y", G."Y" + 3]
define "IOrtusurOnce": Interval[G."X", G."X" + 2] overlaps before Interval[G."Y", G."Y" + 3]
define "IOrtusurSonra": Interval[G."X", G."X" + 2] overlaps after Interval[G."Y", G."Y" + 3]
define "IAyniVeyaOnce": Interval[G."T1", G."T1" + 2 hours] same or before Interval[G."T2", G."T2" + 1 hour]
define "IAcikBulusur": Interval[G."X", G."X" + 2) meets Interval(G."Y", G."Y" + 3]
define "ISaatHassas": Interval[G."T1", G."T1" + 2 hours] overlaps hour of Interval[G."T2", G."T2" + 1 hour]
