"""Çoğunluk oyu (4 Ara 2026), cql-execution yerine 4.0.0-beta.1 ile (uc_motor_kahin.py değiştirilmeden).
Beta, açık null uçta spesifikasyondaki belirsizliği (Uncertainty) döndürür; kâhin bunu null'a yaklaşıklar
(doğrulamadaki V_BELIRSIZLIK deseni). Oylamada sahte sapma sayılmasın diye Uncertainty değeri null'a çevrilir.
Kullanım (smt/ dizininden): python -I -X utf8 ../deneyler/yol_a/a30_beta.py BETA_PAKET_DIZINI [uc_motor_kahin argümanları]
BETA_PAKET_DIZINI: boş bir dizinde `npm install cql-execution@4.0.0-beta.1` ile kurulan paketin
node_modules/cql-execution dizini (sürüm sabit verilmeli; 4 Ara 2026 koşusu 4.0.0-beta.1 ile)."""
import os, runpy, sys
from pathlib import Path
beta = sys.argv[1]
os.environ["CQLJS_MODUL"] = beta
YOL = Path(__file__).resolve().parent
SMT = YOL.parents[1] / "smt"
sys.path.insert(0, str(SMT / "cevirici")); sys.path.insert(0, str(YOL))
import ceviri_dogrulama as t01, ceviri_dogrulama_t4 as t4, ceviri_dogrulama_t5 as t5
cevrilen = {"n": 0}
def sar(f):
    def g(j, *a, **k):
        if isinstance(j, dict) and j.get("t") == "Uncertainty":
            cevrilen["n"] += 1
            return None
        return f(j, *a, **k)
    return g
for m in (t01, t4, t5):
    if hasattr(m, "motor_degeri"):
        m.motor_degeri = sar(m.motor_degeri)
betik = str(YOL / "uc_motor_kahin.py")
sys.argv = [betik] + sys.argv[2:]
try:
    runpy.run_path(betik, run_name="__main__")
finally:
    print(f"[beta] Uncertainty -> null çevrilen değer: {cevrilen['n']}", flush=True)
