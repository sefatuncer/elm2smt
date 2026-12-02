// İkinci bağımsız motor: cql-execution 3.3.2 (Apache-2.0). ELM, cql_arac.mjs'nin `cevir` işleviyle üretilir
// (döngüsel içe aktarmayı önlemek için parametre olarak verilir).
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);
// CQLJS_MODUL: başka bir cql-execution sürümünün paket dizini (ör. 4.0.0-beta.1 karşılaştırması). Varsayılan:
// package.json'da sabitlenen 3.3.2.
const cql = require(process.env.CQLJS_MODUL || "cql-execution");

let _fhir = null;
function fhirHastasi(bundle) {
  // cql-exec-fhir: Bundle'daki Patient kaynağı bağlam hastası olur; diğer kaynaklar retrieve ile döner.
  _fhir ??= require("cql-exec-fhir");
  const ps = _fhir.PatientSource.FHIRv401();
  ps.loadBundles([bundle]);
  const hasta = ps.currentPatient();
  if (!hasta) throw new Error("FHIR Bundle'da Patient kaynağı yok");
  return hasta;
}

const elmOnbellek = new Map();

function elmGetir(cevir, dir, ad, kaynaklar) {
  const anahtar = ad + "\u0000" + (Object.prototype.hasOwnProperty.call(kaynaklar, ad) ? kaynaklar[ad] : "@dosya");
  if (!elmOnbellek.has(anahtar)) {
    const { elm, hatalar } = cevir(dir, ad, kaynaklar);
    if (hatalar.length) throw new Error(`${ad} çeviri hatası: ${hatalar.join("; ")}`);
    elmOnbellek.set(anahtar, elm);
  }
  return elmOnbellek.get(anahtar);
}

function tumElmler(cevir, dir, ad, kaynaklar, acc = {}) {
  if (acc[ad]) return acc;
  const elm = elmGetir(cevir, dir, ad, kaynaklar);
  acc[ad] = elm;
  for (const inc of elm.library.includes?.def ?? []) tumElmler(cevir, dir, inc.path, kaynaklar, acc);
  return acc;
}

function jsonla(v, tip) {
  if (v === null || v === undefined) return null;
  if (typeof v === "boolean") return { t: "Boolean", v };
  if (typeof v === "number") {
    // JS'te Integer ve Decimal ayrımı yok: tanımın sonuç tipi Decimal ise ya da sayı tam değilse Decimal.
    return tip === "Decimal" || !Number.isInteger(v) ? { t: "Decimal", v: String(v) } : { t: "Integer", v };
  }
  if (typeof v === "string") return { t: "String", v };
  // 4.0.0-beta.1: Integer BigInt, Decimal kendi sınıfı (3.3.2'de ikisi de number).
  if (typeof v === "bigint") return { t: "Integer", v: Number(v) };
  if (v?.isDecimal === true) return { t: "Decimal", v: v.toString() };
  if (v instanceof cql.DateTime) return { t: "DateTime", v: v.toString() };
  if (v instanceof cql.Interval) {
    return { t: "Interval", low: jsonla(v.low), lowClosed: v.lowClosed, high: jsonla(v.high), highClosed: v.highClosed };
  }
  if (Array.isArray(v)) return { t: "List", v: v.map((x) => jsonla(x)) };
  if (cql.Date && v instanceof cql.Date) return { t: "Date", v: v.toString() };
  if (v instanceof cql.Quantity) return { t: "Quantity", v: String(v.value), u: v.unit };
  if (v instanceof cql.Code) return { t: "Code", code: v.code, system: v.system ?? null, version: v.version ?? null, display: v.display ?? null };
  if (v instanceof cql.Concept) return { t: "Concept", codes: (v.codes ?? []).map((x) => jsonla(x)), display: v.display ?? null };
  if (v?.constructor?.name === "Uncertainty") return { t: "Uncertainty", low: jsonla(v.low), high: jsonla(v.high) };
  if (v?.constructor === Object) {
    // Tuple: anahtar sırası anlamsızdır
    return { t: "Tuple", v: Object.fromEntries(Object.keys(v).sort().map((k) => [k, jsonla(v[k])])) };
  }
  // Bilinmeyen değer: karşılaştırmada "karşılaştırılamadı" sayılır (yanlış eşleşmeyi önlemek için)
  return { t: "BILINMIYOR", v: `${v?.constructor?.name ?? typeof v}: ${String(v)}` };
}

// Değer kümesi genişletmeleri (isteğe bağlı): istek.degerkumeleri = { url: [[sistem, kod], ...] }.
function kodServisi(degerkumeleri) {
  if (!degerkumeleri) return null;
  const json = Object.fromEntries(Object.entries(degerkumeleri).map(([url, kodlar]) =>
    [url, { "1": kodlar.map(([system, code]) => ({ system, code })) }]));
  return new cql.CodeService(json);
}

export async function degerlendirCqlJs(istek, cevir) {
  const { dir, kutuphane, ifadeler, vakalar } = istek;
  const kodlar = kodServisi(istek.degerkumeleri);
  const sonuc = [];
  for (const vaka of vakalar) {
    const kaynaklar = vaka.kaynaklar ?? {};
    const satir = { id: vaka.id, degerler: {}, hata: null };
    try {
      const elmler = tumElmler(cevir, dir, kutuphane, kaynaklar);
      const ana = elmler[kutuphane];
      const tipler = Object.fromEntries((ana.library.statements?.def ?? []).map((d) => [d.name, (d.resultTypeName ?? "").split("}").pop()]));
      const fhirHasta = vaka.fhir ? fhirHastasi(vaka.fhir) : null;  // salt okunur; ifadeler arasında paylaşılır
      // Değerlendirme zamanı (UTC, epoch ms): Now() ve Today() buna göre döner; yoksa motorun varsayılanı (şimdi).
      const simdi = vaka.simdi != null ? cql.DateTime.fromJSDate(new Date(vaka.simdi), 0) : undefined;
      for (const ad of ifadeler) {
        // her ifade için taze bağlam: bir ifadenin hatası diğerlerini etkilemesin
        const lib = new cql.Library(ana, new cql.Repository(elmler));
        // cql-execution, Unfiltered bağlamda kütüphaneler arası referansı desteklemiyor; boş bir hastayla
        // Patient bağlamında değerlendirilir (ifadeler hasta verisine erişmez).
        const hasta = fhirHasta ?? new cql.Patient({ id: "stub", recordType: "Patient" });
        const ctx = new cql.PatientContext(lib, hasta, kodlar, {}, simdi, new cql.NullMessageListener());
        try {
          const v = await lib.expressions[ad].exec(ctx);
          satir.degerler[ad] = jsonla(v, tipler[ad]);
        } catch (e) {
          satir.degerler[ad] = { t: "HATA", v: String(e?.message ?? e).slice(0, 200) };
        }
      }
    } catch (e) {
      satir.hata = String(e?.message ?? e).slice(0, 500);
    }
    sonuc.push(satir);
  }
  return sonuc;
}
