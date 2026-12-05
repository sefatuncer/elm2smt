// Klinik senaryolar: yayımlanmış WHO HIV ve CDC kütüphanelerinin karar ve gösterge çıktılarını sentetik FHIR
// kayıtlarıyla cql-execution'da koşar (klinik_senaryo.py çağırır).
//
// Kullanım (TZ=UTC verilmeli):
//   node klinik_oynat.mjs --kok SMT/cql2elm --elm ELM_DIZINI --vs degerkumeleri.json --is is.json [--dur]
// CQLJS_MODUL ortam değişkeni başka bir cql-execution paketini gösterebilir (ör. 4.0.0-beta.1); cql-exec-fhir
// her zaman --kok altından yüklenir (cqljs_motor.mjs ile aynı düzen).
// --dur: önemi 'Error' olan Message'da değerlendirmeyi durduran ileti dinleyicisi. Spesifikasyon (Ek B, Message:
//        "Error ... This is the only severity that stops evaluation") bu davranışı ister; motor kendiliğinden durmaz.
// is.json: { "isler": [ { "ad", "kutuphane", "ifadeler": [...], "parametreler": {...},
//                         "vakalar": [ { "id", "bundle": {...}, "simdi": "2026-06-01T12:00:00.000Z",
//                                        "baglam_receteleri": [MedicationRequest, ...] } ] } ] }
// parametreler: { ad: { "tip": "AralikDate", "low": "2026-01-01", "high": "2026-12-31" } | { "tip": "String", "deger": "e1" } }
// (cql-execution parametreleri içerilen kütüphanelere adıyla geçirir; ör. HIVEncounterElements."EncounterId").
// vaka.baglam_receteleri verilirse "ContextPrescriptions" parametresine FHIR nesnesi olarak geçer (CDC öneri kütüphaneleri).
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { createRequire } from "node:module";

function arg(ad, vars) {
  const i = process.argv.indexOf(ad);
  if (i < 0) {
    if (vars !== undefined) return vars;
    throw new Error(`${ad} gerekli`);
  }
  return process.argv[i + 1];
}

const kok = arg("--kok");
const req = createRequire(join(kok, "package.json"));
const cql = process.env.CQLJS_MODUL ? createRequire(join(process.env.CQLJS_MODUL, "package.json"))(".") : req("cql-execution");
const cqlfhir = req("cql-exec-fhir");
const surum = process.env.CQLJS_MODUL
  ? JSON.parse(readFileSync(join(process.env.CQLJS_MODUL, "package.json"), "utf8")).version
  : req("cql-execution/package.json").version;
const dur = process.argv.includes("--dur");

const elmler = {};
for (const f of readdirSync(arg("--elm"))) {
  if (!f.endsWith(".json")) continue;
  const elm = JSON.parse(readFileSync(join(arg("--elm"), f), "utf8"));
  elmler[elm.library.identifier.id] = elm;
}
const repo = new cql.Repository(elmler);
const vs = JSON.parse(readFileSync(arg("--vs"), "utf8"));
const kodServisi = new cql.CodeService(Object.fromEntries(Object.entries(vs).map(([url, kodlar]) =>
  [url, { "1": kodlar.map(([system, code]) => ({ system, code })) }])));

class DuranDinleyici {
  onMessage(source, code, severity, message) {
    if (severity === "Error") throw new Error(`Message Error: ${message}`);
  }
}
const sarici = cqlfhir.FHIRWrapper.FHIRv401();

function seri(v, derinlik = 0) {
  if (v === null || v === undefined) return null;
  if (derinlik > 6) return { t: "DERIN" };
  if (typeof v === "boolean" || typeof v === "string") return v;
  if (typeof v === "number" || typeof v === "bigint") return { t: "Sayi", v: String(v) };
  if (v?.isDecimal === true) return { t: "Sayi", v: v.toString() };
  if (Array.isArray(v)) return { t: "Liste", v: v.map((x) => seri(x, derinlik + 1)) };
  if (v?._json !== undefined && typeof v.getTypeInfo === "function") return { t: "FHIR", id: v._json?.id ?? null };
  const ad = v?.constructor?.name;
  if (["DateTime", "Date", "Time", "Quantity", "Ratio", "Uncertainty"].includes(ad)) return { t: ad, v: v.toString() };
  if (ad === "Interval") {
    return { t: "Interval", low: seri(v.low, derinlik + 1), high: seri(v.high, derinlik + 1) };
  }
  if (ad === "Code") return { t: "Code", system: v.system ?? null, code: v.code ?? null };
  if (ad === "Concept") return { t: "Concept", codes: (v.codes ?? []).map((c) => seri(c, derinlik + 1)) };
  if (v?.constructor === Object) {
    return { t: "Tuple", v: Object.fromEntries(Object.keys(v).sort().map((k) => [k, seri(v[k], derinlik + 1)])) };
  }
  return { t: "BILINMIYOR", v: `${ad ?? typeof v}: ${String(v).slice(0, 80)}` };
}

function parametreler(tanim, vaka) {
  const p = {};
  for (const [ad, x] of Object.entries(tanim ?? {})) {
    if (x.tip === "AralikDate") p[ad] = new cql.Interval(cql.Date.parse(x.low), cql.Date.parse(x.high), true, true);
    else if (x.tip === "String") p[ad] = x.deger;
    else throw new Error(`parametre tipi ${x.tip}`);
  }
  if (vaka.baglam_receteleri) p.ContextPrescriptions = vaka.baglam_receteleri.map((r) => sarici.wrap(r));
  return p;
}

const is = JSON.parse(readFileSync(arg("--is"), "utf8"));
const cikti = { motor: "cql-execution", surum, dur, sonuclar: [] };
for (const isim of is.isler) {
  const lib = new cql.Library(elmler[isim.kutuphane], repo);
  const kayit = { ad: isim.ad, kutuphane: isim.kutuphane, vakalar: [] };
  for (const vaka of isim.vakalar) {
    const satir = { id: vaka.id, degerler: {} };
    const ex = new cql.Executor(lib, kodServisi, parametreler(isim.parametreler, vaka),
      dur ? new DuranDinleyici() : new cql.NullMessageListener());
    const simdi = cql.DateTime.parse(vaka.simdi);
    for (const ad of isim.ifadeler) {
      const ps = cqlfhir.PatientSource.FHIRv401();
      ps.loadBundles([vaka.bundle]);
      try {
        const r = await ex.exec_expression(ad, ps, simdi);
        const pr = Object.values(r.patientResults)[0] ?? {};
        satir.degerler[ad] = seri(pr[ad]);
      } catch (e) {
        satir.degerler[ad] = { t: "HATA", v: String(e?.message ?? e).slice(0, 200) };
      }
    }
    kayit.vakalar.push(satir);
  }
  cikti.sonuclar.push(kayit);
}
process.stdout.write(JSON.stringify(cikti));
