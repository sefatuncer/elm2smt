"""Kanıt arayüzünün oyuncak örneklerle gösterimi (klinik içerik yok).

Çalıştırma (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/ornek_kanit.py

Kütüphaneler her koşuda geçici bir dizine çevrilir; önceden üretilmiş ELM gerekmez.
"""

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceviri_dogrulama import ARAC, CQL, motoru_calistir, ms_to_cql, stub_girdi  # noqa: E402
from elm2smt import Cevirici  # noqa: E402
from kanit import KLINIK_ZAMAN, esdeger, gecerli_kalmali, iki_kopya, kanitla, yeniden_oynat  # noqa: E402

KUTUPHANELER = ("Girdi", "OpT0", "OpT1", "OpOzellik")  # OpOzellik, OpT0 ile OpT1'i içerir


def elm_uret() -> Path:
    """Gösterimin kullandığı kütüphaneleri geçici bir dizine çevirir."""
    d = Path(tempfile.mkdtemp(prefix="elm_ornek_"))
    subprocess.run(["node", str(ARAC), "cevir", "--dir", str(CQL), "--out", str(d), *KUTUPHANELER],
                   check=True, capture_output=True, cwd=ARAC.parent)
    return d


def goster(etiket, s, serbest_tipleri):
    if s.kanitlandi:
        print(f"  [KANITLANDI] {etiket}  ({s.sure_ms:.0f} ms)")
        return
    ko = {a: (ms_to_cql(v) if serbest_tipleri.get(a) == "DateTime" and v is not None else v)
          for a, v in (s.karsi_ornek or {}).items()}
    print(f"  [KARŞI ÖRNEK] {etiket}  neden={s.neden}  ({s.sure_ms:.0f} ms)\n      {ko}")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    elm = elm_uret()
    try:
        goster_hepsi(elm)
    finally:
        shutil.rmtree(elm, ignore_errors=True)


def goster_hepsi(ELM):  # noqa: N803
    for uyum in ("spec", "cqf-js"):
        print(f"== uyum kipi: {uyum}")
        cv = Cevirici(ELM, "OpOzellik", uyum=uyum, zaman_araligi=KLINIK_ZAMAN)
        for q in ("Q1_PencereNullGuvenli", "Q2_KorumaliNullGuvenli", "Q3_HatasizAralik"):
            s = kanitla(cv, q)
            goster(q, s, {a: x.tip for a, x in cv.serbest.items()})
            if not s.kanitlandi:
                yo = yeniden_oynat(s, "OpOzellik", q, cv, lambda at: {"Girdi": stub_girdi(at)}, motoru_calistir)
                print(f"      yeniden oynatma (cqf-js motoru): {yo['sinif']}  motor={yo['motor']}")

    print("== K2 eşdeğerlik (Case1 ile alternatif yazımlar)")
    cv = Cevirici(ELM, "OpOzellik", zaman_araligi=KLINIK_ZAMAN)
    for alt in ("Case1Ayni", "Case1Kaymis"):
        s = esdeger(cv, "Case1", alt, kutuphane1="OpT0")
        goster(f"Case1 ≡ {alt}", s, {a: x.tip for a, x in cv.serbest.items()})

    print("== İlişkisel: Case1, X'te monoton mu? (X1 <= X2 -> Case1(X1) <= Case1(X2), null olmayan girdilerde)")
    c1, c2 = iki_kopya(ELM, "OpT0")
    a, b = c1.tanim("Case1"), c2.tanim("Case1")
    x1, x2 = c1.serbest_degisken_ad("Girdi.X"), c2.serbest_degisken_ad("Girdi.X")
    ihlal = z3.And(z3.Not(x1.nul), z3.Not(x2.nul), x1.v <= x2.v, z3.Not(a.nul), z3.Not(b.nul), a.v > b.v)
    s = gecerli_kalmali(ihlal, [], {**c1.serbest, **c2.serbest})
    goster("Case1 monotonluk", s, {})
    print("== İlişkisel: X null iken Case1, X'in her değerinden daha 'yüksek' bir sınıf veriyor mu? (null güvenliği)")
    # Null iken çıktı, X'in büyük bir değerindeki çıktıdan büyük mü?
    ihlal = z3.And(x1.nul, z3.Not(a.nul), z3.Not(x2.nul), x2.v >= 100, a.v > b.v)
    s = gecerli_kalmali(ihlal, [], {**c1.serbest, **c2.serbest})
    goster("Case1(null) ≤ Case1(X büyük)", s, {})


if __name__ == "__main__":
    main()
