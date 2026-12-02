"""Decimal temsili (OpT0b): ikili kayan noktalı Decimal'in karar sonucunu değiştirdiği durumlar.

Neden: OpT0–OpT5'te Decimal aritmetiğinin bir karşılaştırmaya girdiği tanım yoktu; değer karşılaştırması da 10^-8
toleransla yapılıyor (ceviri_dogrulama.esit). Bu yüzden google/cql'deki G7 (float64) kâhinle değil kod incelemesiyle,
cql-execution 3.3.2'deki aynı davranış (D16) da yoklamayla bulundu. OpT0b, aritmetik sonucunun eşitliği ya da sınırı
belirlediği tanımlar içerir; kâhin Decimal'i tam (rasyonel) modeller.

Desen (değer düzeyinde):
  FLOAT64_DECIMAL  motorun Boolean sonucu, aynı ifadenin IEEE 754 double ile soldan sağa hesabına eşit ve kâhinden farklı

Vektörler gcql_desen.calis ile üretilir (OpT0–OpT2 ile aynı yol). Her motor ayrı süreçte koşulur.
Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/decimal_temsil.py --motor cqf-js|cql-execution|google-cql
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/decimal_temsil.py --motor cql-execution-beta --beta <paket>
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gcql_desen as g  # noqa: E402


def _r(a):
    x = g._g(a, "R")
    return None if x is None else float(x)


# IEEE 754 double ile aynı ifade (CQL'de + ve * soldan sağa; Sum listeyi soldan sağa toplar)
DOUBLE = {
    "SabitToplamEsit": lambda r: 0.1 + 0.2 == 0.3,
    "ToplamEsit": lambda r: (r + 0.1) + 0.2 == r + 0.3,
    "FarkEsit": lambda r: (r + 0.2) - r == 0.2,
    "CarpimEsit": lambda r: r * 3 == (r + r) + r,
    "ToplamSinir": lambda r: (r + 0.1) + 0.2 <= r + 0.3,
    "ToplamListe": lambda r: ((r + 0.1) + 0.1) + 0.1 == r + 0.3,
}


def sinifla(ad, atama, z, z_hata, mj, m_hata, m, ctx):
    if z_hata or m_hata or z is None or not isinstance(m, bool) or ad not in DOUBLE:
        return None
    r = _r(atama)
    if r is None and ad != "SabitToplamEsit":
        return None
    if m == DOUBLE[ad](r) and m != z:
        return "FLOAT64_DECIMAL"
    return None


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--motor", required=True, choices=["cqf-js", "cql-execution", "cql-execution-beta", "google-cql"])
    ap.add_argument("--beta", default=None, help="cql-execution 4.0.0-beta.1 paket dizini (CQLJS_MODUL)")
    ap.add_argument("--tohum", type=int, default=1)
    ap.add_argument("--rastgele", type=int, default=100)
    ap.add_argument("--json", default=None)
    a = ap.parse_args()
    motor = a.motor
    if motor == "cql-execution-beta":
        if not a.beta:
            sys.exit("--beta gerekli")
        os.environ["CQLJS_MODUL"] = a.beta
        motor = "cql-execution"
    a.json = a.json or str(Path(__file__).resolve().parent / "js_desen" / f"opt0b_{a.motor}.json")
    Path(a.json).parent.mkdir(exist_ok=True)
    r = g.calis("OpT0b", a.tohum, a.rastgele, motor=motor, sinifla=sinifla)
    r["motor"] = a.motor
    print(f"== OpT0b [{a.motor} {r['motor_surumu']}]: vaka {r['vaka']}, tanım {r['tanim']}, karşılaştırma "
          f"{r['karsilastirma']}, sapma {r['sapma']}, açıklanamayan {r['desen'].get('aciklanamayan', 0)}, "
          f"motor hatası {r['motor_hatasi']}", flush=True)
    for ad, c in r["tanim_desen"].items():
        print(f"   {ad:18s} {c}", flush=True)
    if r["desen"].get("aciklanamayan"):
        for k, v in r["ornek"].items():
            if k.endswith("|aciklanamayan"):
                print(f"   ! {k}: {v}", flush=True)
    Path(a.json).write_text(json.dumps([r], indent=1, ensure_ascii=True), encoding="utf-8")


if __name__ == "__main__":
    main()
