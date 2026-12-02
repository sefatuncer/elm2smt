// CQL -> ELM çevirisi ve referans değerlendirme (resmi translator/motorun JS derlemesi).
// Paket: @cqframework/cql 5.8.0 (Apache-2.0). Java gerekmez.
//
// Kullanım:
//   node cql_arac.mjs cevir  --dir KUTUPHANE_DIZINI --out CIKTI_DIZINI Ad1 [Ad2 ...]
//   node cql_arac.mjs degerlendir < istek.json > yanit.json
//
// "degerlendir" isteği:
//   { "dir": "...", "kutuphane": "Decision", "ifadeler": ["A","B"], "motor": "cqf-js" | "cql-execution",
//     "vakalar": [ { "id": "v1", "kaynaklar": { "Data": "library Data ...", ... } }, ... ] }
// Her vaka için "kaynaklar" dizindeki dosyaların yerine geçer (stub Data kütüphanesi = test girdisi).
// İsteğe bağlı "fhir": FHIR R4 Bundle (JSON). Yalnız motor "cql-execution" ile, cql-exec-fhir üzerinden
// hasta verisi olarak yüklenir (`using FHIR version '4.0.1'` kütüphaneleri için).
// İsteğe bağlı vaka alanı "simdi": değerlendirme zamanı (UTC, epoch ms); Now() ve Today() buna göre döner.
// Değerlendirme saat dilimi sürecin saat dilimidir; çağıran TZ=UTC vermelidir.

import { readFileSync, writeFileSync, existsSync, mkdirSync } from "node:fs";
import { join } from "node:path";
import { createRequire } from "node:module";
import {
  CqlTranslator, LibraryManager, ModelManager, CqlCompilerOptions,
  createLibrarySourceProvider, stringAsSource, createUcumService, createModelInfoProvider,
} from "@cqframework/cql/cql-to-elm";
import { SystemModelInfoProvider } from "@cqframework/cql/cql";
import { CqlEngine, Environment, EvaluationParams, Code as CqlCode, Tuple as CqlTuple } from "@cqframework/cql/engine";

export const SECENEKLER = ["EnableResultTypes", "EnableLocators", "DisableListDemotion", "DisableListPromotion"];

// FHIR 4.0.1 model bilgisi cql-exec-fhir paketinden okunur (aynı dosyayı çalışma zamanında da kullanır).
const _fhirModelInfo = (() => {
  const yol = join(createRequire(import.meta.url).resolve("cql-exec-fhir"), "..", "modelInfos", "fhir-modelinfo-4.0.1.xml");
  return existsSync(yol) ? readFileSync(yol, "utf8") : null;
})();

let _mm = null;
function modelYoneticisi() {
  if (!_mm) {
    _mm = new ModelManager();
    _mm.modelInfoLoader.registerModelInfoProvider(new SystemModelInfoProvider());
    if (_fhirModelInfo) {
      _mm.modelInfoLoader.registerModelInfoProvider(createModelInfoProvider((ad, sistem, surum) =>
        ad === "FHIR" && (surum == null || surum === "4.0.1") ? stringAsSource(_fhirModelInfo) : null));
    }
  }
  return _mm;
}

// JS derlemesinde varsayılan UCUM servisi yok ("No default UCUM service available"); birimli miktar
// literalleri (ör. 5 'mg') çevrilemiyor. cql-execution'ın bağımlılığı olan @lhncbc/ucum-lhc ile bir
// servis verilir: birim doğrulama ve dönüştürme. Miktar çarpma/bölme desteklenmez (hata fırlatır).
let _ucum = null;
function ucumServisi() {
  if (!_ucum) {
    const ucum = createRequire(import.meta.url)("@lhncbc/ucum-lhc");
    const u = ucum.UcumLhcUtils.getInstance();
    _ucum = createUcumService(
      (deger, kaynak, hedef) => {
        const r = u.convertUnitTo(kaynak, Number(deger), hedef);
        if (r.status !== "succeeded") throw new Error(`UCUM dönüşümü: ${kaynak} -> ${hedef}: ${r.msg}`);
        return String(r.toVal);
      },
      (birim) => {
        const r = u.validateUnitString(birim, true);
        return r.status === "valid" ? null : `geçersiz UCUM birimi: ${birim}`;
      },
      () => { throw new Error("UCUM miktar çarpması desteklenmiyor"); },
      () => { throw new Error("UCUM miktar bölmesi desteklenmiyor"); },
    );
  }
  return _ucum;
}

export function kutuphaneYoneticisi(dir, kaynaklar = {}) {
  const mm = modelYoneticisi();
  const opts = new CqlCompilerOptions();
  opts.setOptions(SECENEKLER.map((o) => CqlCompilerOptions.Options.valueOf(o)));
  const lm = new LibraryManager(mm, opts, null, ucumServisi());
  lm.librarySourceLoader.registerProvider(
    createLibrarySourceProvider((ad /*, ns, surum */) => {
      if (Object.prototype.hasOwnProperty.call(kaynaklar, ad)) return stringAsSource(kaynaklar[ad]);
      const p = dir ? join(dir, `${ad}.cql`) : null;
      return p && existsSync(p) ? stringAsSource(readFileSync(p, "utf8")) : null;
    }),
  );
  return lm;
}

function kaynakMetni(dir, kaynaklar, ad) {
  if (Object.prototype.hasOwnProperty.call(kaynaklar, ad)) return kaynaklar[ad];
  return readFileSync(join(dir, `${ad}.cql`), "utf8");
}

export function cevir(dir, ad, kaynaklar = {}, lm = null) {
  // lm verilirse paylaşılır: include edilen kütüphaneler bir kez derlenir (çok kütüphaneli derlemde hız).
  lm ??= kutuphaneYoneticisi(dir, kaynaklar);
  const t = CqlTranslator.fromText(kaynakMetni(dir, kaynaklar, ad), lm);
  const hatalar = Array.from(t.errors?.asJsReadonlyArrayView?.() ?? t.errors ?? []).map(String);
  const elm = JSON.parse(t.toJson());
  // include edilen kütüphanelerin ELM'si de gerekirse:
  return { elm, hatalar };
}

// Motor değerlerini JSON'a çevir.
export function jsonla(v) {
  if (v === null || v === undefined) return null;
  const tip = v.constructor?.name ?? "";
  if (v instanceof CqlCode) return { t: "Code", code: v.code ?? null, system: v.system ?? null, version: v.version ?? null, display: v.display ?? null };
  if (v instanceof CqlTuple) {
    // Tuple: anahtar sırası anlamsızdır (cqljs_motor.mjs ile aynı biçim)
    const m = v.elements.asJsReadonlyMapView();
    return { t: "Tuple", v: Object.fromEntries([...m.keys()].sort().map((k) => [k, jsonla(m.get(k))])) };
  }
  const ts = typeof v.typeAsString === "string" ? v.typeAsString : "";
  if (ts.endsWith("Boolean")) return { t: "Boolean", v: v.value };
  if (ts.endsWith("Integer")) return { t: "Integer", v: Number(v.value) };
  if (ts.endsWith("Long")) return { t: "Long", v: String(v.value) };
  if (ts.endsWith("Decimal")) return { t: "Decimal", v: String(v.value) };
  if (ts.endsWith("String")) return { t: "String", v: String(v.value) };
  if (ts.endsWith("DateTime") || ts.endsWith("Date") || ts.endsWith("Time")) return { t: ts.split("}").pop(), v: v.toString() };
  if (ts.endsWith("Quantity")) return { t: "Quantity", v: String(v.value), u: v.unit };
  if (typeof v.lowClosed === "boolean" && "low" in v) {
    return { t: "Interval", low: jsonla(v.low), lowClosed: v.lowClosed, high: jsonla(v.high), highClosed: v.highClosed };
  }
  if (ts.startsWith("List") || tip === "List") {
    const out = [];
    const ic = v.value;
    const dizi = ic?.asJsReadonlyArrayView?.() ?? ic?.toArray?.() ?? ic;
    for (const x of dizi) out.push(jsonla(x));
    return { t: "List", v: out };
  }
  return { t: ts || tip, v: String(v) };
}

// cqf-js motoru değerlendirme zamanını dışa açmıyor (EvaluationParams.evaluationDateTime dışa aktarılmayan bir
// Kotlin tipi). Motor saati `new Date()` ile okuduğundan, değerlendirme süresince Date sabit bir ana bağlanır.
const GercekDate = globalThis.Date;
function saatiSabitle(ms) {
  if (ms === undefined || ms === null) {
    globalThis.Date = GercekDate;
    return;
  }
  globalThis.Date = class SabitDate extends GercekDate {
    constructor(...a) {
      if (a.length === 0) super(ms);
      else super(...a);
    }
    static now() {
      return ms;
    }
  };
}

function calistir(lm, kutuphane, adlar) {
  const env = new Environment(lm);
  const eng = new CqlEngine(env);
  const lpb = new EvaluationParams.LibraryParams.Builder();
  if (adlar?.length) lpb.expressionsByName(adlar);
  const epb = new EvaluationParams.Builder();
  epb.libraryByName(kutuphane, lpb.build());
  return eng.evaluate(epb.build());
}

// Çalışma zamanı hatası (ör. geçersiz aralık) bütün kütüphane değerlendirmesini düşürebilir.
// O durumda ifadeler tek tek değerlendirilir; hata veren ifade {t:"HATA"} olarak işaretlenir.
export function degerlendir(istek) {
  const { dir, kutuphane, ifadeler, vakalar } = istek;
  const sonuc = [];
  for (const vaka of vakalar ?? [{ id: "tek", kaynaklar: {} }]) {
    const kaynaklar = vaka.kaynaklar ?? {};
    const satir = { id: vaka.id, degerler: {}, hata: null };
    saatiSabitle(vaka.simdi);
    try {
      const lm = kutuphaneYoneticisi(dir, kaynaklar);
      const res = calistir(lm, kutuphane, ifadeler);
      if (!res.hasExceptions()) {
        const er = res.onlyResultOrThrow;
        for (const ad of ifadeler) {
          const r = er.getByName(ad);
          satir.degerler[ad] = r ? jsonla(r.value) : { t: "YOK" };
        }
      } else {
        for (const ad of ifadeler) {
          const r1 = calistir(lm, kutuphane, [ad]);
          if (r1.hasExceptions()) {
            const e = Array.from(r1.exceptions.asJsReadonlyMapView().values())[0];
            satir.degerler[ad] = { t: "HATA", v: String(e?.message ?? e).slice(0, 200) };
          } else {
            const r = r1.onlyResultOrThrow.getByName(ad);
            satir.degerler[ad] = r ? jsonla(r.value) : { t: "YOK" };
          }
        }
      }
    } catch (e) {
      satir.hata = String(e?.message ?? e).slice(0, 500);
    } finally {
      saatiSabitle(null);
    }
    sonuc.push(satir);
  }
  return sonuc;
}

function argDegeri(args, ad) {
  const i = args.indexOf(ad);
  return i >= 0 ? args[i + 1] : null;
}

const [, , komut, ...args] = process.argv;
if (komut === "cevir") {
  const dir = argDegeri(args, "--dir");
  const out = argDegeri(args, "--out") ?? dir;
  const adlar = args.filter((a, i) => !a.startsWith("--") && !["--dir", "--out"].includes(args[i - 1]));
  mkdirSync(out, { recursive: true });
  let hataVar = false;
  const lm = kutuphaneYoneticisi(dir);
  for (const ad of adlar) {
    let sonuc;
    try {
      sonuc = cevir(dir, ad, {}, lm);
    } catch (e) {  // bir kütüphanenin düşmesi diğerlerini durdurmasın
      hataVar = true;
      console.error(`${ad}: 1 hata\n  ${String(e?.message ?? e).split("\n")[0]}`);
      continue;
    }
    const { elm, hatalar } = sonuc;
    writeFileSync(join(out, `${ad}.json`), JSON.stringify(elm, null, 1));
    if (hatalar.length) { hataVar = true; console.error(`${ad}: ${hatalar.length} hata\n  ` + hatalar.join("\n  ")); }
    else console.error(`${ad}: tamam`);
  }
  process.exit(hataVar ? 1 : 0);
} else if (komut === "degerlendir") {
  const istek = JSON.parse(readFileSync(0, "utf8"));
  let yanit;
  if (istek.motor === "cql-execution") {
    const { degerlendirCqlJs } = await import("./cqljs_motor.mjs");
    yanit = await degerlendirCqlJs(istek, cevir);
  } else {
    yanit = degerlendir(istek);
  }
  // kotlin-logging stdout'a satır yazabiliyor; sonuç işaretçiden sonra gelir.
  const NL = String.fromCharCode(10);
  process.stdout.write(NL + "@@SONUC@@" + NL + JSON.stringify(yanit));
}
