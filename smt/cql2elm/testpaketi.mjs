// Resmi cql-tests paketini çevirip iki motorda değerlendirir (çevirici uyum ölçümü için ham veri).
// Her test iki tek tanımlı kütüphaneye ayrılır: <id>E (test ifadesi, "E") ve <id>O (beklenen çıktı, "O").
// Böylece çıktı ifadesindeki bir çeviri hatası test ifadesinin sonucunu etkilemez.
//
// Kullanım: node testpaketi.mjs --girdi testler.json --elm ELM_DIZINI --cikti sonuc.json
//   testler.json: [{ "id": "C0001", "E": "<cql>", "O": "<cql>" | null }, ...]
// Çıktı: [{ id, ceviri: {E: [hatalar], O: [hatalar]}, cqf: {E, O}, cqljs: {E, O} }, ...]
// Değerler cql_arac.mjs'deki jsonla biçimindedir; çalışma zamanı hatası {t: "HATA"}.

import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";
import { cevir, degerlendir } from "./cql_arac.mjs";
import { degerlendirCqlJs } from "./cqljs_motor.mjs";

function arg(ad) {
  const i = process.argv.indexOf(ad);
  return i >= 0 ? process.argv[i + 1] : null;
}

const testler = JSON.parse(readFileSync(arg("--girdi"), "utf8"));
const elmDizini = arg("--elm");
mkdirSync(elmDizini, { recursive: true });

function kutuphane(ad, ifade) {
  return `library ${ad} version '1.0.0'\n\ndefine "${ad.endsWith("E") ? "E" : "O"}": ${ifade}\n`;
}

async function motorlar(ad, metin, tanim) {
  const istek = { dir: null, kutuphane: ad, ifadeler: [tanim], vakalar: [{ id: ad, kaynaklar: { [ad]: metin } }] };
  const sonuc = {};
  try {
    const r = degerlendir(istek)[0];
    sonuc.cqf = r.hata ? { t: "MOTOR_HATASI", v: r.hata } : r.degerler[tanim];
  } catch (e) {
    sonuc.cqf = { t: "MOTOR_HATASI", v: String(e?.message ?? e).slice(0, 300) };
  }
  try {
    const r = (await degerlendirCqlJs(istek, cevir))[0];
    sonuc.cqljs = r.hata ? { t: "MOTOR_HATASI", v: r.hata } : r.degerler[tanim];
  } catch (e) {
    sonuc.cqljs = { t: "MOTOR_HATASI", v: String(e?.message ?? e).slice(0, 300) };
  }
  return sonuc;
}

const cikti = [];
for (const t of testler) {
  const satir = { id: t.id, ceviri: {}, cqf: {}, cqljs: {} };
  for (const [anahtar, ifade] of [["E", t.E], ["O", t.O]]) {
    if (ifade == null) continue;
    const ad = `${t.id}${anahtar}`;
    const metin = kutuphane(ad, ifade);
    let hatalar;
    try {
      const r = cevir(null, ad, { [ad]: metin });
      hatalar = r.hatalar;
      if (!hatalar.length) writeFileSync(join(elmDizini, `${ad}.json`), JSON.stringify(r.elm));
    } catch (e) {
      hatalar = ["istisna: " + String(e?.message ?? e).slice(0, 300)];
    }
    satir.ceviri[anahtar] = hatalar;
    if (!hatalar.length) {
      const m = await motorlar(ad, metin, anahtar);
      satir.cqf[anahtar] = m.cqf;
      satir.cqljs[anahtar] = m.cqljs;
    }
  }
  cikti.push(satir);
}
writeFileSync(arg("--cikti"), JSON.stringify(cikti));
console.error(`testpaketi: ${cikti.length} test`);
