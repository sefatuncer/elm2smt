"""OpFhir düzeneğinin duyarlılığı: çeviriciye bilinçli bir hata sokup fhir_dogrulama.py'yi koşar.

Düzenek her hatayı yakalamalıdır: uyuşmazlık, beklenmeyen alt küme sınıflaması ya da çöküş. Hatalar seçim tipleri,
seçim tipine dönüşüm, aşırı yükleme çözümü ve sabit koşullu dal budamasını hedefler:
  M1  ilişkisiz FHIR tipleri "uyuyor" sayılır (Is/As hedefi)
  M2  seçim tipine dönüşümde değer hep ilk seçeneğe konur
  M3  aşırı yüklemede imza yok sayılır, aynı ad ve argüman sayısındaki ilk tanım alınır
  M4  ilişkisiz hedefe Is yanlış yerine null
  M5  sabit koşullu if/case dalı budanmaz

Kullanım (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/fhir_mutant.py M1 [--rastgele 300]
Çıkış kodu, --sifir-bekle ile koşan fhir_dogrulama.py'ninkidir: 1 (ya da istisna) hatanın yakalandığını gösterir.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import z3  # noqa: E402

import elm2smt as E  # noqa: E402


def m1():
    asil = E.Cevirici._tip_iliskisi

    def iliski(kaynak, hedef, islem):
        r = asil(kaynak, hedef, islem)
        return True if (not r and kaynak and hedef and kaynak.startswith("FHIR.")) else r

    E.Cevirici._tip_iliskisi = staticmethod(iliski)


def m2():
    asil = E.Cevirici._secenek_karsiligi

    def karsilik(self, kaynak, hedefler, islem):
        r = asil(self, kaynak, hedefler, islem)
        return None if r is None else 0

    E.Cevirici._secenek_karsiligi = karsilik


def m3():
    def dugum(self, lib, ad, n_arg, imza=None):
        for s in (lib.get("statements") or {}).get("def", []):
            if s["name"] == ad and s.get("type") == "FunctionDef" and len(s.get("operand", [])) == n_arg:
                return s
        raise E.AltKumeDisi(f"fonksiyon bulunamadı: {ad}/{n_arg}")

    E.Cevirici._fonksiyon_dugumu = dugum


def m4():
    asil = E.Cevirici._e_Is

    def is_(self, n, lib, kapsam):
        d = asil(self, n, lib, kapsam)
        x = self.ifade(n["operand"], lib, kapsam)
        if not self._secim_eslesen(x, self._hedef_tip_adi(n, "is"), "Is"):
            return E.D("Boolean", E.T, E.F)
        return d

    E.Cevirici._e_Is = is_


def m5():
    def if_(self, n, lib, kapsam):
        tc = E.dogru_mu(self.ifade(n["condition"], lib, kapsam))
        a = self._dalda(tc, n["then"], lib, kapsam)
        b = self._dalda(z3.Not(tc), n["else"], lib, kapsam)
        return E._sec(tc, a, b)

    def case_(self, n, lib, kapsam):
        karsi = self.ifade(n["comparand"], lib, kapsam) if n.get("comparand") else None
        onceki_yok, parcalar = E.T, []
        for item in n["caseItem"]:
            w = self._dalda(onceki_yok, item["when"], lib, kapsam)
            kosul = E.dogru_mu(E._denk(*E._hizala(karsi, w))) if karsi is not None else E.dogru_mu(w)
            parcalar.append((kosul, self._dalda(z3.And(onceki_yok, kosul), item["then"], lib, kapsam)))
            onceki_yok = z3.And(onceki_yok, z3.Not(kosul))
        sonuc = self._dalda(onceki_yok, n["else"], lib, kapsam)
        for kosul, th in reversed(parcalar):
            sonuc = E._sec(kosul, th, sonuc)
        return sonuc

    E.Cevirici._e_If = if_
    E.Cevirici._e_Case = case_


MUTANTLAR = {"M1": m1, "M2": m2, "M3": m3, "M4": m4, "M5": m5}


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in MUTANTLAR:
        raise SystemExit(f"kullanım: fhir_mutant.py {{{'|'.join(MUTANTLAR)}}} [fhir_dogrulama argümanları]")
    MUTANTLAR[sys.argv[1]]()
    import fhir_dogrulama  # mutasyondan sonra yüklenir; aynı elm2smt modülünü kullanır

    sys.argv = ["fhir_dogrulama.py", "--sifir-bekle"] + sys.argv[2:]
    return fhir_dogrulama.main()


if __name__ == "__main__":
    sys.exit(main())
