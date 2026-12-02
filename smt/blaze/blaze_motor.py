"""Blaze (samply/blaze; Clojure değerlendiricisi) için motor bağdaştırıcısı.

Blaze'in sistem düzeyi `$cql` işlemi tek bir CQL ifadesi alır; özel include yoktur. Bu yüzden her (tanım, vaka) için
kendi içinde kapalı bir ifade üretilir:
  - include edilen girdi kütüphanesine başvurular (`G."X"`) vakanın stub kütüphanesindeki literalle değiştirilir;
  - aynı kütüphanedeki tanımlara başvurular parantez içinde açılır;
  - parametreler vakadaki `default` değeriyle (yoksa `null as Tip`) değiştirilir.
Literal gömme spesifikasyona göre anlamı değiştirmez; ama bir motorun başvuruyla literali farklı işlemesi (ör. D6:
`As` düğümü) bu düzenekte görünmez ya da farklı görünür. Raporlarda belirtilir.

Girdi kipi (BLAZE_GIRDI ortam değişkeni ya da calistir(girdi_kipi=...)):
  - "sabit" (varsayılan): girdi literal olarak gömülür. Blaze sabit alt ifadeleri derleme sırasında değerlendirir
    (constant folding); bu kipte motorun derleme zamanı yolu sınanır.
  - "opak": her girdi literali `(if Now() > @1900-01-01T then L else L)` ile sarılır. Anlam aynıdır, ama Blaze ifadeyi
    sabit sayamaz; çalışma zamanı değerlendiricisi sınanır (gerçek verideki duruma yakın). Saat denetimi (SAAT)
    sarmadan önceki ifadeye uygulanır. Parametreler iki kipte de literal kalır (Blaze parametreleri derlemede çözer).

Blaze 1.14.0'ın `$cql` yanıtında Boolean, Decimal, DateTime, Time ve Quantity sonuçları değersiz bir `return`
parametresi olarak gelir (FHIR'da geçersiz; işlem beta). Bu tiplerde ifade `ToString(...)` ile sarılır ve dize geri
çözülür. Blaze'in ToString(DateTime) çıktısı UTC'ye çevrilmiş, ofsetsiz ve sıfır saniye/milisaniyeyi atan bir
biçimdir (ör. `2026-01-01T11:00`); geri çözümde UTC kabul edilir.

Desteklenmeyen sayılanlar (karşılaştırma dışı): liste, aralık ve demet sonuçları; değerlendirme saatine bağlı
tanımlar (Now, Today, TimeOfDay, tek argümanlı CalculateAge*; `$cql` değerlendirme saatini almıyor); Blaze'in
"Unsupported ELM expression" yanıtları; çeviri hataları.

Çıktı biçimi Node/Go düzenekleriyle aynı: vaka başına {"hata": None, "degerler": {ad: {"t": tip, "v": değer}}}.
Yalnız Python standart kitaplığı.
"""
from __future__ import annotations

import http.client
import json
import os
import re
import shutil
import subprocess
import tempfile
import threading
import urllib.parse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SARILAN = {"Boolean", "Decimal", "DateTime", "Time", "Quantity"}
DOGRUDAN = {"Integer", "String", "Date"}
SAAT = re.compile(r"\b(Now|Today|TimeOfDay)\s*\(|\bCalculateAgeIn(Years|Months|Weeks|Days|Hours|Minutes|Seconds)\s*\(")
# Çeviri (CQL->ELM) hatalarının tanılamaları. Dar tutulur: Blaze sabit ifadeleri derlemede değerlendirdiği için bazı
# çalışma zamanı hataları da derlemede gelir (ör. "Invalid date 'February 29' as '2023' is not a leap year").
CEVIRI_HATASI = re.compile(r"Could not resolve|Could not determine|Syntax error|mismatched input|extraneous input|"
                           r"no viable alternative|missing '|token recognition|Call to operator|ambiguous|"
                           r"Could not find|Expected an expression of type", re.I)
DIAG = Counter()  # görülen OperationOutcome tanılamaları (gözden geçirme için)
GIRDI_KIPI = os.environ.get("BLAZE_GIRDI", "sabit")
OPAK_KOSUL = "Now() > @1900-01-01T"


# ---- CQL metni ----
def _yorumsuz(satir: str) -> str:
    """Tırnak dışındaki // yorumunu atar."""
    tek = cift = False
    i = 0
    while i < len(satir):
        c = satir[i]
        if c == "\\" and (tek or cift):
            i += 2
            continue
        if c == "'" and not cift:
            tek = not tek
        elif c == '"' and not tek:
            cift = not cift
        elif c == "/" and not tek and not cift and satir[i:i + 2] == "//":
            return satir[:i].rstrip()
        i += 1
    return satir


def kutuphane_coz(metin: str) -> dict:
    satirlar = [_yorumsuz(s) for s in metin.splitlines()]
    if "/*" in "\n".join(satirlar):
        raise ValueError("blok yorumu desteklenmiyor")
    k = {"include": {}, "param": {}, "def": {}}
    for s in satirlar:
        m = re.match(r"\s*include\s+(\w+)\s+version\s+'[^']*'\s+called\s+(\w+)", s)
        if m:
            k["include"][m.group(2)] = m.group(1)
        m = re.match(r'\s*parameter\s+"([^"]+)"\s+(\w+)(?:\s+default\s+(.+))?\s*$', s)
        if m:
            k["param"][m.group(1)] = (m.group(2), m.group(3))
    govde = "\n".join(satirlar)
    for m in re.finditer(r'^define\s+(?!function)"([^"]+)"\s*:\s*(.*?)(?=^define\s|\Z)', govde, re.M | re.S):
        k["def"][m.group(1)] = m.group(2).strip()
    return k


def stub_degerleri(metin: str) -> dict:
    return {m.group(1): m.group(2).strip() for m in re.finditer(r'^define\s+"([^"]+)"\s*:\s*(.+)$', metin, re.M)}


def _ikame(govde: str, kut: dict, girdiler: dict, paramlar: dict, yigin=(), opak=False) -> str:
    """Tırnak duyarlı tarama: alias."X" ve alias.X -> girdi literali; "Ad" -> tanım (parantezli) ya da parametre.
    opak=True: girdi literali çalışma zamanında opak bir koşulla sarılır (modül belgesi)."""
    out, i, n = [], 0, len(govde)
    while i < n:
        c = govde[i]
        if c == "'":  # dize literali: olduğu gibi
            j = i + 1
            while j < n and govde[j] != "'":
                j += 2 if govde[j] == "\\" else 1
            out.append(govde[i:j + 1])
            i = j + 1
            continue
        m = re.match(r'(\w+)\.(?:"([^"]+)"|([A-Za-z_]\w*))', govde[i:]) if (i == 0 or not re.match(r"[\w.]", govde[i - 1])) else None
        if m and m.group(1) in kut["include"]:
            ad = m.group(2) or m.group(3)
            lib = kut["include"][m.group(1)]
            if ad not in girdiler.get(lib, {}):
                raise KeyError(f"girdi yok: {lib}.{ad}")
            lit = girdiler[lib][ad]
            out.append(f"(if {OPAK_KOSUL} then {lit} else {lit})" if opak else "(" + lit + ")")
            i += m.end()
            continue
        if c == '"':
            j = govde.index('"', i + 1)
            ad = govde[i + 1:j]
            if ad in kut["def"]:
                if ad in yigin:
                    raise ValueError(f"döngülü tanım: {ad}")
                out.append("(" + _ikame(kut["def"][ad], kut, girdiler, paramlar, yigin + (ad,), opak) + ")")
            elif ad in paramlar:
                out.append("(" + paramlar[ad] + ")")
            else:
                out.append(govde[i:j + 1])
            i = j + 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def sonuc_tipi(elm_def: dict) -> str | None:
    t = elm_def.get("resultTypeName")
    if t:
        return t.rsplit("}", 1)[-1]
    return None  # liste, aralık, demet: resultTypeSpecifier


# ---- HTTP ----
class Istemci:
    def __init__(self, taban: str, zaman_asimi=60):
        u = urllib.parse.urlparse(taban)
        self.host, self.port, self.yol = u.hostname, u.port or 80, u.path.rstrip("/")
        self.zaman_asimi = zaman_asimi
        self._yerel = threading.local()

    def _baglanti(self):
        b = getattr(self._yerel, "b", None)
        if b is None:
            b = self._yerel.b = http.client.HTTPConnection(self.host, self.port, timeout=self.zaman_asimi)
        return b

    def istek(self, yontem, yol, govde=None):
        veri = json.dumps(govde).encode("utf-8") if govde is not None else None
        baslik = {"Accept": "application/fhir+json"}
        if veri is not None:
            baslik["Content-Type"] = "application/fhir+json"
        for deneme in range(3):
            try:
                b = self._baglanti()
                b.request(yontem, self.yol + yol, body=veri, headers=baslik)
                r = b.getresponse()
                ham = r.read()
                try:
                    return r.status, json.loads(ham.decode("utf-8") or "null")
                except (UnicodeDecodeError, json.JSONDecodeError):
                    # Blaze bazı dize sonuçlarında geçersiz JSON üretiyor (ör. eşi olmayan UTF-16 yarımı); kaydedilir.
                    return r.status, {"resourceType": "_GECERSIZ_JSON", "ham": ham[:300].decode("utf-8", "replace")}
            except (http.client.HTTPException, ConnectionError, TimeoutError, OSError):
                self._yerel.b = None
                if deneme == 2:
                    raise
        return None

    def cql(self, ifade: str):
        return self.istek("POST", "/$cql", {"resourceType": "Parameters",
                                            "parameter": [{"name": "expression", "valueString": ifade}]})


def surum(taban: str) -> str:
    _, cs = Istemci(taban).istek("GET", "/metadata")
    return "blaze " + str(((cs or {}).get("software") or {}).get("version", "?"))


# ---- yanıt çözümü ----
def _dt_coz(s: str):
    m = re.fullmatch(r"(-?\d{4,})-(\d\d)-(\d\d)T(\d\d):(\d\d)(?::(\d\d)(?:\.(\d{1,9}))?)?", s)
    if not m:
        return None
    y, mo, d, h, mi, se, fr = m.groups()
    ms = (fr or "0")[:3].ljust(3, "0")
    return f"@{y}-{mo}-{d}T{h}:{mi}:{se or '00'}.{ms}Z"


def yanit_coz(kod, yanit, tip: str):
    if isinstance(yanit, dict) and yanit.get("resourceType") == "OperationOutcome":
        diag = "; ".join(str(i.get("diagnostics", i.get("code"))) for i in yanit.get("issue", []))
        DIAG[re.sub(r"\d+", "N", diag)[:120]] += 1
        if diag.startswith("Unsupported"):
            return {"t": "HATA", "v": "unsupported expression: " + diag}
        if CEVIRI_HATASI.search(diag) and "Invalid interval" not in diag:
            return {"t": "DERLEME", "v": diag}
        return {"t": "HATA", "v": diag}
    if isinstance(yanit, dict) and yanit.get("resourceType") == "_GECERSIZ_JSON":
        DIAG["geçersiz JSON yanıtı"] += 1
        return {"t": "?", "v": "GECERSIZ_JSON: " + yanit["ham"]}
    if kod != 200 or not isinstance(yanit, dict):
        DIAG[f"HTTP {kod}"] += 1
        return {"t": "HATA", "v": f"unsupported expression: HTTP {kod}"}
    ps = [p for p in yanit.get("parameter", []) if p.get("name") == "return"]
    if not ps:
        return None
    if len(ps) > 1 or "part" in ps[0]:
        return {"t": "HATA", "v": "unsupported expression: skaler olmayan sonuç"}
    p = ps[0]
    if "valueInteger" in p:
        return {"t": "Integer", "v": p["valueInteger"]}
    if "valueDate" in p:
        return {"t": "Date", "v": "@" + p["valueDate"]}
    if "valueString" in p:
        s = p["valueString"]
        if tip == "Boolean":
            return {"t": "Boolean", "v": s == "true"} if s in ("true", "false") else {"t": "?", "v": s}
        if tip == "Decimal":
            return {"t": "Decimal", "v": s}
        if tip == "DateTime":
            v = _dt_coz(s)
            return {"t": "DateTime", "v": v} if v else {"t": "?", "v": s}
        if tip == "String":
            return {"t": "String", "v": s}
        return {"t": "?", "v": s}
    DIAG["değersiz return (" + tip + ")"] += 1
    return {"t": "HATA", "v": "unsupported expression: değersiz return"}


# ---- motor ----
def calistir(kutuphane: str, ifadeler: list, vakalar: list, elm_dizini: Path, cql_dizini: Path, taban: str,
             is_parcacigi=12, girdi_kipi=None) -> list:
    girdi_kipi = girdi_kipi or GIRDI_KIPI
    assert girdi_kipi in ("sabit", "opak"), girdi_kipi
    kut = kutuphane_coz((Path(cql_dizini) / f"{kutuphane}.cql").read_text(encoding="utf-8"))
    gecici = None
    if elm_dizini is None:  # sonuç tipleri için ELM: resmi çevirmenin JS derlemesiyle (smt/cql2elm)
        arac = Path(__file__).resolve().parents[1] / "cql2elm" / "cql_arac.mjs"
        gecici = elm_dizini = Path(tempfile.mkdtemp(prefix="elm_blaze_"))
        subprocess.run(["node", str(arac), "cevir", "--dir", str(cql_dizini), "--out", str(gecici),
                        *sorted(set(kut["include"].values())), kutuphane], check=True, capture_output=True, cwd=arac.parent)
    elm = json.loads((Path(elm_dizini) / f"{kutuphane}.json").read_text(encoding="utf-8"))["library"]
    if gecici:
        shutil.rmtree(gecici, ignore_errors=True)
    tipler = {s["name"]: sonuc_tipi(s) for s in elm["statements"]["def"]}
    istemci = Istemci(taban)
    metinler, plan = {}, []
    for v in vakalar:
        girdiler = {lib: stub_degerleri(v["kaynaklar"][lib]) for lib in set(kut["include"].values())
                    if lib in v["kaynaklar"]}
        pmetin = v["kaynaklar"].get(kutuphane)
        pkut = kutuphane_coz(pmetin) if pmetin else kut
        paramlar = {a: (d if d else f"null as {t}") for a, (t, d) in pkut["param"].items()}
        satir = {}
        for ad in ifadeler:
            tip = tipler.get(ad)
            if tip not in SARILAN | DOGRUDAN:
                satir[ad] = ("SABIT", {"t": "HATA", "v": "unsupported expression: skaler olmayan tanım"})
                continue
            ifade = _ikame(kut["def"][ad], kut, girdiler, paramlar)
            if SAAT.search(ifade):
                satir[ad] = ("SABIT", {"t": "HATA", "v": "unsupported expression: değerlendirme saatine bağlı"})
                continue
            if girdi_kipi == "opak":
                ifade = _ikame(kut["def"][ad], kut, girdiler, paramlar, opak=True)
            if tip in SARILAN:
                ifade = f"ToString({ifade})"
            metinler.setdefault(ifade, tip)
            satir[ad] = ("METIN", ifade)
        plan.append(satir)

    def tek(ifade):
        kod, yanit = istemci.cql(ifade)
        return ifade, yanit_coz(kod, yanit, metinler[ifade])

    with ThreadPoolExecutor(is_parcacigi) as h:
        sonuclar = dict(h.map(tek, list(metinler)))
    cikti = []
    for satir in plan:
        cikti.append({"hata": None, "degerler": {ad: (x if tur == "SABIT" else sonuclar[x]) for ad, (tur, x) in satir.items()}})
    return cikti


if __name__ == "__main__":
    import sys
    sys.stdout.reconfigure(encoding="utf-8")
    print(surum(sys.argv[1] if len(sys.argv) > 1 else "http://localhost:8081/fhir"))
