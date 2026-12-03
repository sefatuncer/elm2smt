"""Çekirdek çevirinin duyarlılığı: çeviriciye bilinçli anlamsal hatalar sokup desen sınıflayıcılı doğrulamayı koşar.

Soru: sonradan yazılmış desenler, çeviricinin kendi hatasını "bilinen ayrışma" diye yutabilir mi?
Her hata tek bir kuralı bozar. Her hata, o işlemi sınayan kütüphanede iki motorla (cqf-js ve cql-execution 3.3.2)
koşulur ve hatasız taban koşuyla (aynı tohum, aynı girdi sayısı) karşılaştırılır. Sonuç sınıfları:
  yakalandi      en az bir uyuşmazlık hiçbir desene uymuyor (açıklanamayan > 0) ya da doğrulama çöküyor
  gizli          açıklanamayan 0, ama uyuşmazlıklar tabandan farklı. İki alt durum tanım farkından (tanim_farki)
                 elle ayrılır:
                   maskelendi  etkilenen tanımların uyuşmazlığı kayboldu: bozuk kâhin motorun kendi ayrışmasına uydu
                   yutuldu     etkilenen tanımlarda uyuşmazlık sürüyor ama hepsi bir desene uyuyor. Desenler motorun
                               döndürdüğü değeri tanımlar, beklenen değeri değil; motor bilinen ayrışmasını
                               gösterdikçe kâhinin hatası da o desene yazılır.
  etkisiz        açıklanamayan 0 ve uyuşmazlık sayısı tabanla aynı (kural bu girdilerde sınanmıyor ya da hata eşdeğer)
  Hatalı koşu ile taban koşunun girdileri çözücü yüzünden birkaç vaka farklıdır; ilgisiz tanımlarda küçük oynamalar
  (±%3'e kadar) bundandır. İlk sürüm "yutuldu"yu tek desenin artmasıyla tanımlıyordu ve bu oynamalar yüzünden
  yanlış etiketliyordu; ikinci sürüm toplamın yönüne bakıyordu ve M14'teki yutulmayı "maskelendi" sayıyordu
  (4 Ara 2026, gözden geçirme). Bu yüzden gizli koşular tanım düzeyinde okunur.
Hatalar (kütüphane; çakıştığı bilinen ayrışma):
  M1  or: null ile true null verir (Kleene tablosu bozuk)                               OpT0
  M2  liste üyeliği: null eleman sorgusu null verir (null'un listede aranması yok)        OpT0
  M3  aralık üyeliği: kapalı null sınır sınırsız değil, bilinmiyor sayılır                 OpT1
  M4  start/end: açık sınırda ardıl/öncül alınmaz                                         OpT1
  M5  aralık üyeliği: açık null uçta bilinen öteki uca eşit nokta için doğru kuralı yok   OpT1  (D4: cql-execution)
  M6  geçersiz aralık (başlangıç > bitiş) hata vermez                                     OpT1  (D2: cql-execution)
  M7  Message 'Error' önemiyle hata vermez                                                OpT2  (D15: cql-execution)
  M8  singleton from birden çok elemanda hata vermez                                       OpT3  (ilk koşuda yanlışlıkla OpT2'de
      koşulmuştu; OpT2'de singleton from yok, sonuç 'etkisiz' çıktı. 4 Ara 2026'da OpT3'e taşındı)
  M9  Combine: null eleman sonucu null yapar                                               OpT4  (D8: cqf-js)
  M10 Substring: başlangıç uzunluğa eşitse null                                            OpT4  (B4: iki motor da)
  M11 PositionOf bir fazla döner                                                           OpT4
  M12 ay/yıl ekleme ay sonuna kırpılmaz                                                    OpT5
  M13 ay/yıl süresi ay sonu kırpması olmadan sayılır                                       OpT5  (D10: cqf-js)
  M14 hafta sınırı Pazar yerine Perşembe                                                   OpT5  (D11 benzeri)
  M15 Date/DateTime aralık dışı aritmetik hata vermez                                      OpT5  (D12: cql-execution)

Kullanım (smt/ dizininden):
  .venv/Scripts/python.exe -I -X utf8 cevirici/cekirdek_mutant.py tek M3 -- ../deneyler/yol_a/js_desen_t012.py --motor cqf-js ...
  .venv/Scripts/python.exe -I -X utf8 cevirici/cekirdek_mutant.py hepsi --cikti DIZIN [--tohum 31] [--paralel 3]
  .venv/Scripts/python.exe -I -X utf8 cevirici/cekirdek_mutant.py ozetle --cikti DIZIN   (yalnız yeniden sınıflama)
"""
from __future__ import annotations

import argparse
import json
import runpy
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

KOK = Path(__file__).resolve().parent
SMT = KOK.parent
YOL_A = SMT.parent / "deneyler" / "yol_a"
sys.path.insert(0, str(KOK))
import z3  # noqa: E402

import elm2smt as E  # noqa: E402
from elm2smt import D, F, T  # noqa: E402


# ---- hatalar ----
def _hata_yok_say(onek):
    asil = E.Cevirici._hata_ekle

    def h(self, kosul, aciklama):
        if str(aciklama).startswith(onek):
            return None
        return asil(self, kosul, aciklama)

    E.Cevirici._hata_ekle = h


def m1():
    E.kleene_or = lambda a, b: D("Boolean", z3.Or(a.nul, b.nul), z3.Or(a.v, b.v))


def m2():
    asil = E._listede

    def listede(x, ls):
        r = asil(x, ls)
        return D("Boolean", z3.And(z3.Not(ls.nul), x.nul), z3.And(z3.Not(x.nul), r.v))

    E._listede = listede


def _aralikta_degisik(kapali_null_bilinmiyor=False, ek_yok=False):
    def aralikta(x, iv):
        lo, hi, lc, hc = iv.v
        x, lo = E._hizala(x, lo)
        _, hi = E._hizala(x, hi)
        if x.tip == "Any":
            x = E.null_deger(iv.nokta)
        E._skaler(x, "in")
        tip = iv.nokta
        if lc:
            alt = D("Boolean", lo.nul, lo.v <= x.v) if kapali_null_bilinmiyor else D("Boolean", F, z3.If(lo.nul, T, lo.v <= x.v))
        else:
            alt = D("Boolean", lo.nul, lo.v < x.v)
        if hc:
            ust = D("Boolean", hi.nul, x.v <= hi.v) if kapali_null_bilinmiyor else D("Boolean", F, z3.If(hi.nul, T, x.v <= hi.v))
        else:
            ust = D("Boolean", hi.nul, x.v < hi.v)
        r = E.kleene_and(alt, ust)
        ek = F
        if tip in E.ADIM and not ek_yok:
            ek = z3.Or(
                z3.And(lo.nul if not lc else F, z3.Not(hi.nul), x.v == E._bit(hi, hc, tip)),
                z3.And(hi.nul if not hc else F, z3.Not(lo.nul), x.v == E._bas(lo, lc, tip)),
            )
        nul = z3.Or(x.nul, z3.And(z3.Not(ek), r.nul))
        v = z3.Or(ek, r.v)
        return D("Boolean", z3.And(z3.Not(iv.nul), nul), z3.And(z3.Not(iv.nul), v))
    return aralikta


def m3():
    E._aralikta = _aralikta_degisik(kapali_null_bilinmiyor=True)


def m4():
    asil = E._uc

    def uc(iv, alt):
        if iv.tip == "Interval" and iv.nokta in E.ADIM:
            lo, hi, lc, hc = iv.v
            b, kapali = (lo, lc) if alt else (hi, hc)
            if not kapali:
                return D(iv.nokta, z3.Or(iv.nul, b.nul), b.v)
        return asil(iv, alt)

    E._uc = uc


def m5():
    E._aralikta = _aralikta_degisik(ek_yok=True)


def m6():
    _hata_yok_say("geçersiz aralık")


def m7():
    _hata_yok_say("Message: Error")


def m8():
    _hata_yok_say("singleton from")


def m9():
    def combine(self, n, lib, kapsam):
        ls = self._liste(n, lib, kapsam, "source")
        ayirici = self.ifade(n["separator"], lib, kapsam) if n.get("separator") is not None else E.null_deger("String")
        ayirici = E._hizala(ayirici, E.null_deger("String"))[0]
        ayr = z3.If(ayirici.nul, E.dize_val(""), ayirici.v)
        acc, ilk, null_el = E.dize_val(""), T, F
        for m, e in ls.v:
            if e.tip == "Any":
                null_el = z3.Or(null_el, m)
                continue
            e = E._hizala(e, E.null_deger("String"))[0]
            null_el = z3.Or(null_el, z3.And(m, e.nul))
            al = z3.And(m, z3.Not(e.nul))
            acc = z3.If(al, z3.If(ilk, e.v, z3.Concat(acc, ayr, e.v)), acc)
            ilk = z3.And(ilk, z3.Not(al))
        return D("String", z3.Or(ls.nul, ilk, null_el), acc)

    E.Cevirici._e_Combine = combine


def m10():
    def substring(self, n, lib, kapsam):
        st, bas, uz = self._dize_ops(n, lib, kapsam, ("stringToSub", "startIndex", "length"))
        disari = z3.Or(bas.v < 0, bas.v >= z3.Length(st.v))
        nul = z3.Or(st.nul, bas.nul, disari)
        if uz is None:
            return D("String", nul, z3.SubString(st.v, bas.v, z3.Length(st.v)))
        uzv = z3.If(uz.nul, z3.Length(st.v), uz.v)
        return D("String", nul, z3.SubString(st.v, bas.v, uzv))

    E.Cevirici._e_Substring = substring


def m11():
    asil = E.Cevirici._e_PositionOf

    def position(self, n, lib, kapsam):
        r = asil(self, n, lib, kapsam)
        return D("Integer", r.nul, r.v + 1)

    E.Cevirici._e_PositionOf = position


def m12():
    def ekle(gun, adet, birim):
        y, m, d = E._gun_bilesenleri(gun)
        if birim == "Year":
            y2, m2 = y + adet, m
        else:
            top = y * 12 + (m - 1) + adet
            y2, m2 = top / 12, top % 12 + 1
        return E._gun_sayisi(y2, m2, d)

    E._takvim_ekle = ekle


def m13():
    def ileri(p, a, b):
        (ya, ma, da, ta), (yb, mb, db, tb) = a, b
        if p == "Year":
            return (yb - ya) - z3.If(E._lex_buyuk((ma, da, ta), (mb, db, tb)), 1, 0)
        return (yb - ya) * 12 + (mb - ma) - z3.If(E._lex_buyuk((da, ta), (db, tb)), 1, 0)

    E._ileri_takvim_suresi = ileri


def m14():
    E._hafta_no = lambda x: E._z(x) / 7


def m15():
    _hata_yok_say("Date aralık dışı")
    _hata_yok_say("DateTime aralık dışı")


HATALAR = {f"M{i}": globals()[f"m{i}"] for i in range(1, 16)}
KUTUPHANE = {"M1": "OpT0", "M2": "OpT0", "M3": "OpT1", "M4": "OpT1", "M5": "OpT1", "M6": "OpT1", "M7": "OpT2",
             "M8": "OpT3", "M9": "OpT4", "M10": "OpT4", "M11": "OpT4", "M12": "OpT5", "M13": "OpT5", "M14": "OpT5",
             "M15": "OpT5"}
MOTORLAR = ["cqf-js", "cql-execution"]


def tek(hata: str, betik_ve_arg: list[str]):
    if hata != "M0":
        HATALAR[hata]()
    betik = str(Path(betik_ve_arg[0]).resolve())
    sys.argv = [betik] + betik_ve_arg[1:]
    sys.path.insert(0, str(Path(betik).parent))
    runpy.run_path(betik, run_name="__main__")


def _komut(hata, kut, motor, tohum, cikti: Path):
    js = cikti / f"{hata}_{kut}_{motor}.json"
    py = [sys.executable, "-I", "-X", "utf8", str(KOK / "cekirdek_mutant.py"), "tek", hata, "--"]
    if kut in ("OpT0", "OpT1", "OpT2"):
        return py + [str(YOL_A / "js_desen_t012.py"), "--motor", motor, "--kutuphane", kut, "--tohum", str(tohum),
                     "--rastgele", "100", "--json", str(js)], js
    if kut == "OpT3":
        return py + [str(KOK / "ceviri_dogrulama_t23.py"), "--motor", motor, "--tohum", str(tohum), "--json", str(js)], js
    if kut == "OpT4":
        return py + [str(KOK / "ceviri_dogrulama_t4.py"), "--motor", motor, "--tohum", str(tohum), "--json", str(js)], js
    return py + [str(KOK / "ceviri_dogrulama_t5.py"), "--motor", motor, "--tohum", str(tohum), "--rastgele", "100",
                 "--json", str(js)], js


def _ozet(js: Path, kut: str):
    """(uyuşmazlık, açıklanamayan, desen sayıları) — üç doğrulayıcının çıktı biçimi farklı."""
    d = json.loads(js.read_text(encoding="utf-8"))
    if isinstance(d, list):  # js_desen_t012
        r = d[0]
        desen = dict(r["desen"])
        return r["sapma"], desen.pop("aciklanamayan", 0), desen
    T_ = d["tanimlar"]
    if kut == "OpT3":  # ham çıktı; desenler siniflandir_t23 ile atanır
        import siniflandir_t23 as S23
        uy, acik, desen = 0, 0, {}
        for tanim, x in T_.items():
            uy += x["uyusmazlik"]
            for _tur, g, _z, m in x.get("hepsi", []):
                dd = S23.desenler(tanim, g, d["motor"], m)
                if dd:
                    desen[dd[0]] = desen.get(dd[0], 0) + 1
                else:
                    acik += 1
        return uy, acik, desen
    uy = sum(t["uyusmazlik"] for t in T_.values())
    acik = sum(t.get("aciklanamayan", 0) for t in T_.values())
    desen = {}
    for t in T_.values():
        for k, v in (t.get("desen") or {}).items():
            if k != "aciklanamayan":
                desen[k] = desen.get(k, 0) + v
    return uy, acik, desen


def _sinif(uy: int, taban_uy: int) -> str:
    """Açıklanamayanı 0 olan koşunun sınıfı (bkz. modül belgesi)."""
    return "etkisiz" if uy == taban_uy else "gizli"


def _tanimlar(js: Path) -> dict:
    """Tanım -> uyuşmazlık sayısı (üç doğrulayıcının çıktı biçimi)."""
    d = json.loads(js.read_text(encoding="utf-8"))
    if isinstance(d, list):
        return {t: sum(v.values()) for t, v in (d[0].get("tanim_desen") or {}).items()}
    return {t: x["uyusmazlik"] for t, x in d["tanimlar"].items() if x["uyusmazlik"]}


def ozetle(cikti: Path):
    """Var olan çıktılardan (M*_OpT*_motor.json) özeti yeniden üretir; koşu yapmaz."""
    sonuclar = []
    for js in sorted(cikti.glob("M*_OpT*_*.json"), key=lambda x: (int(x.name.split("_")[0][1:]), x.name)):
        h, k, m = js.stem.split("_", 2)
        uy, acik, desen = _ozet(js, k)
        sonuclar.append({"hata": h, "kutuphane": k, "motor": m, "uyusmazlik": uy, "aciklanamayan": acik, "desen": desen})
    taban = {(s["kutuphane"], s["motor"]): s for s in sonuclar if s["hata"] == "M0"}
    for s in sonuclar:
        tb = taban[(s["kutuphane"], s["motor"])]
        s.update({"taban_uyusmazlik": tb["uyusmazlik"], "taban_desen": tb["desen"]})
        s["desen_farki"] = {d: s["desen"].get(d, 0) - tb["desen"].get(d, 0) for d in set(s["desen"]) | set(tb["desen"])
                            if s["desen"].get(d, 0) != tb["desen"].get(d, 0)}
        s["sinif"] = "taban" if s["hata"] == "M0" else "yakalandi" if s["aciklanamayan"] > 0 else _sinif(s["uyusmazlik"], tb["uyusmazlik"])
        if s["sinif"] == "gizli":
            a, b2 = _tanimlar(cikti / f"M0_{s['kutuphane']}_{s['motor']}.json"), _tanimlar(cikti / f"{s['hata']}_{s['kutuphane']}_{s['motor']}.json")
            s["tanim_farki"] = {t: [a.get(t, 0), b2.get(t, 0)] for t in sorted(set(a) | set(b2)) if a.get(t, 0) != b2.get(t, 0)}
    (cikti / "ozet_yeniden.json").write_text(json.dumps(sonuclar, indent=1, ensure_ascii=False), encoding="utf-8")
    for s in sonuclar:
        print(f"{s['hata']:4s} {s['kutuphane']:5s} {s['motor']:14s} {s['sinif']:11s} uyuşmazlık {s['taban_uyusmazlik']} -> "
              f"{s['uyusmazlik']}, açıklanamayan {s['aciklanamayan']}")
        for t, (x, y) in s.get("tanim_farki", {}).items():
            print(f"       {t}: {x} -> {y}")
    hatalar = sorted({s["hata"] for s in sonuclar if s["hata"] != "M0"}, key=lambda x: int(x[1:]))
    ozet = {h: sorted({s["sinif"] for s in sonuclar if s["hata"] == h}) for h in hatalar}
    en_az_bir = [h for h in hatalar if "yakalandi" in ozet[h]]
    print(f"en az bir motorda yakalanan: {len(en_az_bir)}/{len(hatalar)}; hiçbirinde yakalanmayan: "
          f"{', '.join(h + ' ' + '/'.join(ozet[h]) for h in hatalar if h not in en_az_bir) or '-'}")


def hepsi(cikti: Path, tohum: int, paralel: int):
    cikti.mkdir(parents=True, exist_ok=True)
    isler = [("M0", k, m) for k in ("OpT0", "OpT1", "OpT2", "OpT3", "OpT4", "OpT5") for m in MOTORLAR]
    isler += [(h, KUTUPHANE[h], m) for h in HATALAR for m in MOTORLAR]

    def kos(is_):
        h, k, m = is_
        kom, js = _komut(h, k, m, tohum, cikti)
        t0 = time.time()
        p = subprocess.run(kom, capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=str(SMT))
        (cikti / f"{h}_{k}_{m}.log").write_text(p.stdout[-20000:] + "\n--- stderr ---\n" + p.stderr[-20000:], encoding="utf-8")
        return {"hata": h, "kutuphane": k, "motor": m, "kod": p.returncode, "sure_sn": round(time.time() - t0, 1),
                "json": js.name if js.exists() else None}

    with ThreadPoolExecutor(max_workers=paralel) as ex:
        sonuclar = list(ex.map(kos, isler))
    taban = {}
    for s in sonuclar:
        if s["hata"] == "M0":
            assert s["kod"] == 0 and s["json"], s
            taban[(s["kutuphane"], s["motor"])] = _ozet(cikti / s["json"], s["kutuphane"])
    for s in sonuclar:
        tb = taban[(s["kutuphane"], s["motor"])]
        if s["kod"] != 0 or not s["json"]:
            s["sinif"] = "yakalandi"
            s["neden"] = "cokus"
            continue
        uy, acik, desen = _ozet(cikti / s["json"], s["kutuphane"])
        s.update({"uyusmazlik": uy, "aciklanamayan": acik, "desen": desen, "taban_uyusmazlik": tb[0], "taban_desen": tb[2]})
        if s["hata"] == "M0":
            s["sinif"] = "taban"
        elif acik > 0:
            s["sinif"] = "yakalandi"
        else:
            s["sinif"] = _sinif(uy, tb[0])
    (cikti / "ozet.json").write_text(json.dumps(sonuclar, indent=1, ensure_ascii=False), encoding="utf-8")
    for s in sonuclar:
        print(f"{s['hata']:4s} {s['kutuphane']:5s} {s['motor']:14s} {s.get('sinif', '?'):11s} uyuşmazlık "
              f"{s.get('taban_uyusmazlik', '-')} -> {s.get('uyusmazlik', '-')}, açıklanamayan {s.get('aciklanamayan', '-')}, "
              f"{s['sure_sn']} s", flush=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    if len(sys.argv) > 1 and sys.argv[1] == "tek":
        ayrac = sys.argv.index("--")
        tek(sys.argv[2], sys.argv[ayrac + 1:])
        return
    ap = argparse.ArgumentParser()
    ap.add_argument("kip", choices=["hepsi", "ozetle"])
    ap.add_argument("--cikti", required=True)
    ap.add_argument("--tohum", type=int, default=31)
    ap.add_argument("--paralel", type=int, default=3)
    a = ap.parse_args()
    if a.kip == "ozetle":
        ozetle(Path(a.cikti))
        return
    hepsi(Path(a.cikti), a.tohum, a.paralel)


if __name__ == "__main__":
    main()
