"""JS motorlarında (cqf-js 5.8.0, cql-execution 3.3.2 ve 4.0.0-beta.1) OpT0–OpT2 sapmalarının değer düzeyinde
adlandırılmış desenlere bağlanması.

Amaç: "açıklanamayan 0" ölçütünü her motorda aynı biçimde uygulamak. OpT3–OpT5'te JS motorlarının sınıflaması zaten
değer düzeyinde (siniflandir_t23.py, ceviri_dogrulama_t4.py, ceviri_dogrulama_t5.py); OpT0–OpT2'de ise önceki hüküm
uyuşmazlık türüne (değer farkı / kâhin hatası) ve uyum kipine dayanıyordu.

Vektörler gcql_desen.calis ile üretilir (google/cql ile aynı yol ve tohum); yalnız motor ve sınıflayıcı değişir.
Desenler (her biri yalnız kendi girdi koşulunda ve motorun değeriyle geçerli):
  D1_NULL_SINIRLI_ARALIK  (cqf-js) iki sınırı null aralık null kabul ediliyor. Değer düzeyinde ölçüt: bir girdi null ve
                          motorun sonucu, D1'i modelleyen "cqf-js" uyum kipindeki kâhinin sonucuyla (hata dahil) aynı
  D2_GECERSIZ_ARALIK      (cql-execution) başlangıcı bitişinden sonra olan aralık hata vermiyor (gcql_desen.GECERSIZ)
  D3_IKI_NULL_SINIR       (cql-execution 3.3.2) `start of Interval[X, Y]`, X ve Y null: kâhin Integer'ın en küçük
                          değeri (kapalı null sınır), motor null
  D4_ACIK_NULL_UC         (cql-execution 3.3.2) `X in Interval(Y, 10)`, Y null ve X = 9: kâhin doğru, motor null
  D15_MESAJ_HATA_YOK      (cql-execution) Message önemi 'Error' ve koşul doğru: hata yok, motor kaynak değeriyle sürüyor
  V_BELIRSIZLIK           (cql-execution 4.0.0-beta.1) açık null uçta motor Uncertainty döndürüyor; kâhin null'a
                          yaklaşıklıyor (ceviri_dogrulama_t5.siniflandir ile aynı desen)

Her motor ayrı süreçte koşulur (Z3 süreç içi durumu vektör kümesini etkiliyor).
Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/js_desen_t012.py --motor cqf-js
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/js_desen_t012.py --motor cql-execution
  .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/js_desen_t012.py --motor cql-execution-beta --beta <paket dizini>
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gcql_desen as g  # noqa: E402
from elm2smt import AltKumeDisi, Cevirici, D, degerlendir  # noqa: E402

t01 = g.t01
INT_MIN = -2 ** 31

MESAJ_HATA = {
    "MesajHata": lambda a, m: g._g(a, "B1") is True and m == g._g(a, "X"),
    "MesajDalda": lambda a, m: g._g(a, "B1") is True and m == g._g(a, "X"),
    "MesajSonraki": lambda a, m: g._g(a, "X") is not None and g._g(a, "X") > 3 and m == g._g(a, "X") + 1,
}

_cqf_terimleri = {}


def _cqf_terim(ctx, ad):
    """Tanımın "cqf-js" uyum kipindeki (D1'i modelleyen) çevirisi; önbellekli."""
    k = (ctx["kutuphane"], ad)
    if k not in _cqf_terimleri:
        cv = Cevirici(ctx["elm"], ctx["kutuphane"], uyum="cqf-js")
        try:
            d = cv.tanim(ad)
            _cqf_terimleri[k] = (d, cv.serbest, cv.hata_kosulu(ad))
        except AltKumeDisi:
            _cqf_terimleri[k] = None
    return _cqf_terimleri[k]


def sinifla_uret(motor_adi: str):
    beta = motor_adi == "cql-execution-beta"

    def sinifla(ad, atama, z, z_hata, mj, m_hata, m, ctx):
        if motor_adi == "cqf-js":
            if any(x is None for x in atama.values()):
                t = _cqf_terim(ctx, ad)
                if t:
                    d, serbest, hata = t
                    ac = {a: atama.get(a) for a in serbest}
                    zc_hata = degerlendir(D("Boolean", t01.F, hata), ac, serbest)
                    zc = None if zc_hata else degerlendir(d, ac, serbest)
                    if (zc_hata == m_hata) if (zc_hata or m_hata) else t01.esit(zc, m):
                        return "D1_NULL_SINIRLI_ARALIK"
            return None
        if z_hata and not m_hata and ad in g.GECERSIZ and g.GECERSIZ[ad](atama):
            return "D2_GECERSIZ_ARALIK"
        x, y = g._g(atama, "X"), g._g(atama, "Y")
        if not beta and ad == "Start1" and not z_hata and not m_hata and x is None and y is None \
                and z == INT_MIN and m is None:
            return "D3_IKI_NULL_SINIR"
        if not beta and ad == "IntIkiAcik" and not z_hata and not m_hata and y is None and x == 9 \
                and z is True and m is None:
            return "D4_ACIK_NULL_UC"
        if z_hata and not m_hata and ad in MESAJ_HATA and MESAJ_HATA[ad](atama, m):
            return "D15_MESAJ_HATA_YOK"
        if beta and not z_hata and not m_hata and z is None and isinstance(m, tuple) and m[0] == "?" \
                and isinstance(m[1], dict) and m[1].get("t") == "Uncertainty":
            return "V_BELIRSIZLIK"
        return None

    return sinifla


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--motor", required=True, choices=["cqf-js", "cql-execution", "cql-execution-beta"])
    ap.add_argument("--beta", default=None, help="cql-execution 4.0.0-beta.1 paket dizini (CQLJS_MODUL)")
    ap.add_argument("--kutuphane", nargs="+", default=["OpT0", "OpT1", "OpT2"])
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
    a.json = a.json or str(Path(__file__).resolve().parent / "js_desen" / f"opt012_{a.motor}.json")
    Path(a.json).parent.mkdir(exist_ok=True)
    sinifla = sinifla_uret(a.motor)
    tum = []
    for k in a.kutuphane:
        r = g.calis(k, a.tohum, a.rastgele, motor=motor, sinifla=sinifla)
        r["motor"] = a.motor
        tum.append(r)
        print(f"== {k} [{a.motor} {r['motor_surumu']}]: vaka {r['vaka']}, tanım {r['tanim']}, karşılaştırma "
              f"{r['karsilastirma']}, sapma {r['sapma']}, açıklanamayan {r['desen'].get('aciklanamayan', 0)}, "
              f"motor hatası {r['motor_hatasi']}", flush=True)
        for d, c in sorted(r["desen"].items()):
            print(f"   {d:28s} {c}", flush=True)
        if r["desen"].get("aciklanamayan"):
            for ad, c in r["tanim_desen"].items():
                if c.get("aciklanamayan"):
                    print(f"   ! {ad}: {c}  örnek: {r['ornek'].get(ad + '|aciklanamayan')}", flush=True)
        Path(a.json).write_text(json.dumps(tum, indent=1, ensure_ascii=True), encoding="utf-8")


if __name__ == "__main__":
    main()
