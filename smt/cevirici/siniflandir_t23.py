"""OpT3 uyuşmazlıklarının desenlere göre sınıflandırılması.

ceviri_dogrulama_t23.py çıktısındaki her uyuşmazlık girdisi için bilinen ayrışma desenleri sınanır. Hiçbir
desene uymayan uyuşmazlık "aciklanamayan" sayılır; hedef sıfırdır. Desenler:
  iki_null_aralik  tanımdaki bir aralığın iki sınırı da null ve motor null, false ya da 0 veriyor (D1: cqf-js; D3 ailesi:
                   cql-execution)
  B2_uc_nokta      `X properly included in Interval[Y, Y+3]` ve X bir uca eşit. ELM mantıksal spesifikasyonu
                   (çevirici, cqf-js, resmi test): yanlış; spesifikasyonun Ek B'si (cql-execution 4.0.0-beta.1): doğru
  D5_properin      motor ProperIn için null döndürdü (cql-execution 3.3.2'de düğüm yok; sessizce null)
  B1_ayrik         return cümlesi olmayan sorgunun sonucunda yinelenen eleman var (cql-execution ayıklıyor)
  V_belirsizlik    motor açık null uçta spesifikasyondaki belirsizliği (Uncertainty) döndürdü; çevirici null'a
                   yaklaşıklıyor
  G13_exists_null  (google-cql) listede null ve dolu eleman birlikte varken exists false (Ek B: "true if the list
                   contains any non-null elements")
  DESTEK_YOK       (google-cql) motor işlemi desteklemiyor: Interval<Integer> için `included in` ve `includes`
                   aşırı yüklemesi çözülemiyor ("could not resolve IncludedIn(Interval<System.Integer>, ...)";
                   ileti JSON'da tutulmadığı için sabit ifadeyle yoklanarak doğrulandı, 1 Ara 2026). Veriden bağımsız

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/siniflandir_t23.py cevirici/testler/dogrulama_t23_*.json
"""

from __future__ import annotations

import collections
import json
import sys
from pathlib import Path

# Tanım -> aralık sınırlarını belirleyen girdi alanları (her aralık için bir alan; alan null ise iki sınır da null).
ARALIK_ALANLARI = {
    "OPencerede": ["T1"], "OPencereSay": ["T1"],
    **{a: ["T1", "T2"] for a in ("IOrtusur", "IOnce", "ISonra", "IAyniVeyaOnce", "ISaatHassas")},
    **{a: ["X", "Y"] for a in ("IBulusur", "IBulusurOnce", "IBaslar", "IBiter", "ITamIcinde", "IEsit",
                               "IOrtusurOnce", "IOrtusurSonra", "IAcikBulusur")},
    "IIcinde": ["X"], "IKapsar": ["X"], "INoktaTam": ["Y"],
}


def _yineleme(ogeler):
    gorulen = []
    for o in ogeler:
        if o in gorulen:
            return True
        gorulen.append(o)
    return False


GCQL_DESTEKSIZ = {"IIcinde", "IKapsar"}


def desenler(tanim, g, motor, m_repr):
    out = []
    if motor == "google-cql":
        if tanim == "LVar" and g["L"] is not None and None in g["L"] \
                and any(e is not None for e in g["L"]) and m_repr == "False":
            out.append("G13_exists_null")
        if tanim in GCQL_DESTEKSIZ and m_repr == "'HATA'":
            out.append("DESTEK_YOK")
    if "Uncertainty" in m_repr:
        out.append("V_belirsizlik")
    # Motor değeri de koşula dahil: null aralık (D1) ya da null sınırlı aralığın yanlış işlenmesi (D3) yalnız null,
    # false ya da 0 (sayım) üretir. Başka bir değer bu desene bağlanmaz (gevşek desen başka bir kök nedeni yutmasın).
    if any(g[a] is None for a in ARALIK_ALANLARI.get(tanim, [])) and m_repr in ("None", "False", "0"):
        out.append("iki_null_aralik")
    if tanim == "INoktaTam":
        if m_repr == "None":
            out.append("D5_properin")
        elif g["X"] is not None and g["Y"] is not None and g["X"] in (g["Y"], g["Y"] + 3):
            out.append("B2_uc_nokta")
    if motor == "cql-execution":
        if tanim == "LFiltre" and g["X"] is not None:
            secilen = [e for e in g["L"] if e is not None and e > g["X"]]
            if _yineleme(secilen):
                out.append("B1_ayrik")
        if tanim in ("OYuksekSay", "OTekYuksek"):
            esik = 5 if tanim == "OYuksekSay" else 8
            secilen = [json.dumps(o, sort_keys=True) for o in g["Olcumler"] if o["deger"] is not None and o["deger"] > esik]
            if _yineleme(secilen):
                out.append("B1_ayrik")
    return out


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    for yol in sys.argv[1:]:
        r = json.loads(Path(yol).read_text(encoding="utf-8"))
        print(f"\n### {Path(yol).name}: motor {r['motor']} {r.get('motor_surumu', '')}, uyum {r['uyum']}, {r['vaka_sayisi']} vaka")
        toplam = collections.Counter()
        print("| Tanım | Uyuşmazlık | Desenler | Açıklanamayan |\n|---|---:|---|---:|")
        for tanim, x in r["tanimlar"].items():
            if not x["uyusmazlik"]:
                continue
            c, aciksiz = collections.Counter(), 0
            for tur, g, z, m in x.get("hepsi", []):
                d = desenler(tanim, g, r["motor"], m)
                if not d:
                    aciksiz += 1
                c[d[0] if d else "-"] += 1
            toplam.update(c)
            toplam["aciklanamayan"] += aciksiz
            print(f"| {tanim} | {x['uyusmazlik']} | {dict(c)} | {aciksiz} |")
        print(f"\nToplam: {dict(toplam)}")


if __name__ == "__main__":
    main()
