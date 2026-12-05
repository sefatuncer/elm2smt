"""Girdi kaynağı ablasyonu (girdi_ablasyonu.py) için Online Resource 1 tablosu: kütüphane, motor ve davranış başına her
kaynağın bulduğu tanım–vektör çifti sayısı, beş tohumun en küçük–en büyük değeri. Ayrıca bütçeler ve ilk koşunun
açıklanamayan sayıları (OpT4_t*_ilk.json).

Kullanım: python -I -X utf8 girdi_ablasyonu_tablo.py <ablasyon dizini> <çıktı .tex>
"""
from __future__ import annotations

import json
import re
import sys
from collections import defaultdict
from pathlib import Path

KAYNAKLAR = ["sinir", "cozucu", "aday_rastgele", "saf_gercekci", "saf_tam", "sabit_test"]
KUTUPHANE = {"OpT0": "Logic", "OpT0b": "Decimal", "OpT1": "Intervals", "OpT2": "Errors", "OpT3": "Lists",
             "OpT4": "Strings"}
MOTOR = {"cqf-js": "reference", "cql-execution": "cql-execution"}
# Desen -> tablo etiketi (katalog kodu ya da kısa açıklama). Aynı etikete düşen desenler toplanır.
ETIKET = {
    "D1_NULL_SINIRLI_ARALIK": "D1", "iki_null_aralik|cqf-js": "D1",
    "D2_GECERSIZ_ARALIK": "D2", "D3_IKI_NULL_SINIR": "D3", "iki_null_aralik|cql-execution": "D3",
    "D4_ACIK_NULL_UC": "D4", "D5_properin": "D5", "B1_ayrik": "B1", "D15_MESAJ_HATA_YOK": "D15",
    "LENGTH_NULL_HATA": "D6", "LASTPOS_BOS_DESEN": "D7", "COMBINE_NULL_ELEMAN": "D8",
    "COMBINE_NULL_AYIRICI_NULL": "D8", "COMBINE_NULL_AYIRICI_METIN": "D9", "SUBSTRING_UZUNLUKTA": "B4",
    "FLOAT64_DECIMAL": "D16",
    "INT_TASMA_SARMA": "D17",
    "DEC_TASMA_DENETIMSIZ": "D18",
    "SURE_TASMA_SARMA": "D19",
    "DIZE_LITERAL_KACIS": "D20",
}
SIRA = list(dict.fromkeys(ETIKET.values()))
BASLIK = (r"Library & Engine & Behaviour & Boundary & Solver & \shortstack[r]{Random\\ candidates} & "
          r"\shortstack[r]{Random,\\ clinical} & \shortstack[r]{Random,\\ full range} & Fixed \\")


def yukle(dizin, ilk=False):
    kos = defaultdict(dict)
    for yol in sorted(Path(dizin).glob("OpT*_t*.json")):
        m = re.fullmatch(r"(OpT\w+?)_t(\d+)(_ilk)?\.json", yol.name)
        if not m or bool(m.group(3)) != ilk:
            continue
        kos[m.group(1)][int(m.group(2))] = json.loads(yol.read_text(encoding="utf-8"))
    return kos


def aralik(xs):
    lo, hi = min(xs), max(xs)
    f = (lambda n: f"{n:,}".replace(",", "{,}"))
    return f(lo) if lo == hi else f"{f(lo)}--{f(hi)}"


def main():
    dizin, cikti = Path(sys.argv[1]), Path(sys.argv[2])
    kos = yukle(dizin)
    satirlar, butceler, aciklanamayan = [], [], defaultdict(list)
    for kut in KUTUPHANE:
        if kut not in kos:
            continue
        tohumlar = sorted(kos[kut])
        rs = [kos[kut][t] for t in tohumlar]
        bt = {mo: [[r["tanim_vektor_cifti"][mo].get(k, 0) for r in rs] for k in KAYNAKLAR] for mo in MOTOR}
        hucre_b = lambda b: ["--" if not any(x) else aralik(x) for x in b]
        if bt["cqf-js"] == bt["cql-execution"]:
            satirlar.append((KUTUPHANE[kut], "both", r"\emph{pairs tested}", hucre_b(bt["cqf-js"]), len(rs)))
        else:
            for mo in MOTOR:
                satirlar.append((KUTUPHANE[kut], MOTOR[mo], r"\emph{pairs tested}", hucre_b(bt[mo]), len(rs)))
        for mo in MOTOR:
            butceler.append((kut, mo, {k: [r["tanim_vektor_cifti"][mo].get(k, 0) for r in rs] for k in KAYNAKLAR}))
            yok = [all(r["tanim_vektor_cifti"][mo].get(k, 0) == 0 for r in rs) for k in KAYNAKLAR]  # kaynak yok
            toplam = defaultdict(lambda: [[0] * len(rs) for _ in KAYNAKLAR])
            for i, r in enumerate(rs):
                for desen, kaynaklar in r["tespit"][mo].items():
                    if desen == "aciklanamayan":
                        aciklanamayan[(kut, mo)].append(sum(kaynaklar.values()))
                        continue
                    et = ETIKET.get(f"{desen}|{mo}") or ETIKET.get(desen)
                    if et is None:
                        raise SystemExit(f"etiketsiz desen: {kut} {mo} {desen}")
                    for j, k in enumerate(KAYNAKLAR):
                        toplam[et][j][i] += kaynaklar.get(k, 0)
            for et in sorted(toplam, key=SIRA.index):
                hucre = ["--" if yok[j] else aralik(toplam[et][j]) for j in range(len(KAYNAKLAR))]
                satirlar.append((KUTUPHANE[kut], MOTOR[mo], et, hucre, len(rs)))
    tohum_sayisi = sorted({n for *_, n in satirlar})
    s = [r"\begin{longtable}{@{}lll" + "r" * len(KAYNAKLAR) + "@{}}",
         r"\caption{Pairs of definition and input that revealed each behaviour, by input source, minimum to maximum "
         r"over five seeds}\label{tab:sources}\\",
         r"\toprule",
         BASLIK,
         r"\midrule\endfirsthead",
         r"\toprule",
         BASLIK,
         r"\midrule\endhead",
         r"\botrule\endlastfoot"]
    onceki = None
    for kut, mo, et, hucre, _ in satirlar:
        bas = kut if kut != onceki else ""
        if kut != onceki and onceki is not None:
            s.append(r"\midrule")
        onceki = kut
        s.append(f"{bas} & {mo} & {et} & " + " & ".join(hucre) + r" \\")
    s.append(r"\end{longtable}")
    cikti.write_text("\n".join(s) + "\n", encoding="utf-8")
    print(f"{len(satirlar)} satır; tohum sayıları {tohum_sayisi}")
    print("Bütçe (tanım–vektör çifti, en küçük–en büyük):")
    for kut, mo, b in butceler:
        print(f"  {KUTUPHANE[kut]:9s} {MOTOR[mo]:13s} " + ", ".join(f"{k} {aralik(v)}" for k, v in b.items() if any(v)))
    print("Açıklanamayan (ana koşular):", dict(aciklanamayan) or "yok")
    ilk = yukle(dizin, ilk=True)
    for kut, tt in ilk.items():
        for t, r in sorted(tt.items()):
            for mo in MOTOR:
                a = r["tespit"][mo].get("aciklanamayan")
                if a:
                    print(f"İlk koşu {KUTUPHANE[kut]} tohum {t} {MOTOR[mo]}: açıklanamayan {a}")


if __name__ == "__main__":
    main()
