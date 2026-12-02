"""Çoğunluk oyu: üç motordan dört motora geçiş (aynı vektörler, aynı çiftler; dördüncü motor eklenir).

Yapısal gözlem: üç motorda "çoğunluk yanlış" çiftinde yanlış grup en az iki motordur. Dördüncü motor doğru tarafa
katılsa bile doğru grup en çok iki olur, beraberlik çıkar; çoğunluk doğru olamaz. Aynı nedenle "çoğunluk doğru" çifti
"çoğunluk yanlış"a dönemez. Geriye şu geçişler kalır: yanlış -> yanlış | yok; doğru -> doğru | yok;
yok -> doğru | yanlış | yok. Ortak hata (bütün motorlar aynı yanlış değer) dördüncü motor aynı değeri verirse sürer.

Girdi yalnız tanım düzeyinde sınıf sayılarıdır (uc_motor_kahin.py çıktısının "tanim_sinif" ve
"dort_motor.tanim_sinif" alanları). Bir tanımda yanlışta kalan çift sayısı bu yüzden bir aralıktır:
  [max(0, yanlış4 - yok3), min(yanlış3, yanlış4)].
Aralık tek değere inerse geçiş kesindir; çıktı her sayının kesin olup olmadığını yazar. Çıktıda çift düzeyindeki
geçiş sayımı ("dort_motor_gecis") varsa sayılar ondan kesin olarak alınır.

Çalıştırma (smt/ dizininden): .venv/Scripts/python.exe -I -X utf8 ../deneyler/yol_a/a30_gecis.py SONUC.json [SONUC2.json ...]
"""
import argparse
import json
import sys

D, Y, K, O = "cogunluk_dogru", "cogunluk_yanlis", "cogunluk_yok", "ortak_hata"


def gecis(uc: dict, dort: dict) -> dict:
    t = {"yanlis3": 0, "yanlis4": 0, "kalan_alt": 0, "kalan_ust": 0, "dogru_yoka_alt": 0, "dogru_yoka_ust": 0,
         "ortak3": 0, "ortak4": 0}
    for ad in set(uc) | set(dort):
        a = {s: uc.get(ad, {}).get(s, 0) for s in (D, Y, K, O)}
        b = {s: dort.get(ad, {}).get(s, 0) for s in (D, Y, K, O)}
        t["yanlis3"] += a[Y]
        t["yanlis4"] += b[Y]
        t["kalan_alt"] += max(0, b[Y] - a[K])
        t["kalan_ust"] += min(a[Y], b[Y])
        # Dördüncü motor yalnız kendisi saptığında yeni sapan çift doğar (öteki üçü kâhinle aynı); bu çiftler doğru ya
        # da yok sınıfına düşer, yanlışa düşemez. Üç motorda sapan her çift dört motorda da sapar.
        yeni = sum(b.values()) - sum(a.values())
        assert yeni >= 0, (ad, a, b)
        # doğru -> doğru | yok; doğru4 = doğruda kalan + yoktan doğruya + yeni çiftlerden doğruya
        t["dogru_yoka_alt"] += max(0, a[D] - b[D])
        t["dogru_yoka_ust"] += max(0, a[D] - max(0, b[D] - a[K] - yeni))
        t["yeni_cift"] = t.get("yeni_cift", 0) + yeni
        t["ortak3"] += a[O]
        t["ortak4"] += b[O]
    return t


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("sonuc", nargs="+", help="uc_motor_kahin.py --blaze çıktıları (JSON); toplam hepsinin üstünden")
    a = ap.parse_args()
    toplam = {}
    kayitlar = [r for f in a.sonuc for r in json.load(open(f, encoding="utf-8"))]
    for r in kayitlar:
        if "dort_motor" not in r:
            continue
        if "dort_motor_gecis" in r:
            t = kesin(r["dort_motor_gecis"])
            # Kesin sayım tanım düzeyindeki sınıf sayılarıyla tutarlı olmalı.
            assert t["yanlis3"] == sum(c.get(Y, 0) for c in r["tanim_sinif"].values()), r["kutuphane"]
            assert t["yanlis4"] == sum(c.get(Y, 0) for c in r["dort_motor"]["tanim_sinif"].values()), r["kutuphane"]
        else:
            t = gecis(r["tanim_sinif"], r["dort_motor"]["tanim_sinif"])
        for k, v in t.items():
            toplam[k] = toplam.get(k, 0) + v
        yazdir(r["kutuphane"], t)
    yazdir("toplam", toplam)


def kesin(g: dict) -> dict:
    """uc_motor_kahin.py'nin çift düzeyindeki geçiş sayımından ("tanım|sınıf3|sınıf4" -> çift) kesin sayılar."""
    m = {}
    for k, n in g.items():
        _, k3, k4 = k.split("|")
        m[k3, k4] = m.get((k3, k4), 0) + n
    assert m.get((Y, D), 0) == 0 and m.get((D, Y), 0) == 0, "yapısal gözlem çiğnendi"
    kalan = m.get((Y, Y), 0)
    dogru_yoka = m.get((D, K), 0)
    return {"yanlis3": sum(n for (a, _), n in m.items() if a == Y), "yanlis4": sum(n for (_, b), n in m.items() if b == Y),
            "kalan_alt": kalan, "kalan_ust": kalan, "dogru_yoka_alt": dogru_yoka, "dogru_yoka_ust": dogru_yoka,
            "yeni_cift": sum(n for (a, _), n in m.items() if a == "sapma_yok"),
            "ortak3": sum(n for (a, _), n in m.items() if a == O), "ortak4": sum(n for (_, b), n in m.items() if b == O)}


def aralik(alt, ust):
    return f"{alt}" if alt == ust else f"{alt}–{ust}"


def yazdir(ad, t):
    kalan = aralik(t["kalan_alt"], t["kalan_ust"])
    yoka = aralik(t["yanlis3"] - t["kalan_ust"], t["yanlis3"] - t["kalan_alt"])
    yeni = aralik(t["yanlis4"] - t["kalan_ust"], t["yanlis4"] - t["kalan_alt"])
    dy = aralik(t["dogru_yoka_alt"], t["dogru_yoka_ust"])
    print(f"{ad}: yanlış (üç motor) {t['yanlis3']}; beraberliğe dönen {yoka}; yanlışta kalan {kalan}; "
          f"doğruya dönen 0 (yapısal); yeni yanlış {yeni}; doğrudan beraberliğe düşen {dy}; "
          f"ortak hata {t['ortak3']} -> {t['ortak4']}; yalnız dördüncü motorun saptığı yeni çift {t.get('yeni_cift', 0)}")


if __name__ == "__main__":
    main()
