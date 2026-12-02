"""FHIR 4.0.1 ModelInfo'dan tip bilgisi (FHIR tip soyutlaması için).

ModelInfo (cql-exec-fhir paketindeki fhir-modelinfo-4.0.1.xml; çevirmen de aynı dosyayı kullanır) okunur.
Her sınıf için kalıtımla birleştirilmiş alan listesi tutulur.

Tip belirteci gösterimi:
    ("Named", "FHIR.Observation" | "System.String")
    ("List", belirteç)
    ("Choice", (belirteç, ...))

İlkel sınıf: kalıtım zincirinde System tipli bir `value` alanı olan sınıf (string, code, dateTime,
ObservationStatus gibi kod alt tipleri...). Bunlar System tipine eşlenir; FHIRHelpers dönüşümleri
(ToString, ToBoolean, ToDateTime...) bu eşleme altında özdeşliktir.
"""

from __future__ import annotations

import functools
import xml.etree.ElementTree as ET
from pathlib import Path

_NS = {"m": "urn:hl7-org:elm-modelinfo:r1"}
_XSI_TYPE = "{http://www.w3.org/2001/XMLSchema-instance}type"
FHIR_URI = "http://hl7.org/fhir"

VARSAYILAN_YOL = (Path(__file__).resolve().parent.parent / "cql2elm" / "node_modules" / "cql-exec-fhir"
                  / "lib" / "modelInfos" / "fhir-modelinfo-4.0.1.xml")


def _ad(tam: str) -> str:
    """'FHIR.Observation' -> 'FHIR.Observation'; 'System.String' aynen; ad alanı yoksa FHIR varsayılır."""
    return tam if "." in tam.split(".", 1)[0] or tam.startswith(("FHIR.", "System.")) else f"FHIR.{tam}"


def _belirtec(dugum) -> tuple:
    t = dugum.get(_XSI_TYPE, "")
    if t.endswith("NamedTypeSpecifier"):
        ns = dugum.get("namespace") or dugum.get("modelName") or "FHIR"
        return ("Named", f"{ns}.{dugum.get('name')}")
    if t.endswith("ListTypeSpecifier"):
        if dugum.get("elementType"):
            return ("List", ("Named", _ad(dugum.get("elementType"))))
        ic = dugum.find("m:elementTypeSpecifier", _NS)
        return ("List", _belirtec(ic))
    if t.endswith("ChoiceTypeSpecifier"):
        secenekler = dugum.findall("m:choice", _NS) or dugum.findall("m:type", _NS)
        return ("Choice", tuple(_belirtec(c) for c in secenekler))
    raise ValueError(f"bilinmeyen tip belirteci: {t}")


class ModelInfo:
    def __init__(self, yol: Path | str = VARSAYILAN_YOL):
        kok = ET.parse(str(yol)).getroot()
        self._ham: dict[str, tuple[str | None, dict]] = {}
        for ti in kok.findall("m:typeInfo", _NS):
            if not ti.get(_XSI_TYPE, "").endswith("ClassInfo"):
                continue
            ad = f"{ti.get('namespace') or 'FHIR'}.{ti.get('name')}"
            alanlar = {}
            for el in ti.findall("m:element", _NS):
                if el.get("elementType"):
                    alanlar[el.get("name")] = ("Named", _ad(el.get("elementType")))
                else:
                    alanlar[el.get("name")] = _belirtec(el.find("m:elementTypeSpecifier", _NS))
            taban = ti.get("baseType")
            self._ham[ad] = (_ad(taban) if taban else None, alanlar)

    def var_mi(self, ad: str) -> bool:
        return ad in self._ham

    @functools.lru_cache(maxsize=None)
    def alanlar(self, ad: str) -> dict:
        """Kalıtımla birleştirilmiş alanlar {ad: belirteç}."""
        if ad not in self._ham:
            return {}
        taban, kendi = self._ham[ad]
        sonuc = dict(self.alanlar(taban)) if taban else {}
        sonuc.update(kendi)
        return sonuc

    @functools.lru_cache(maxsize=None)
    def ilkel_tip(self, ad: str) -> str | None:
        """İlkel sınıfsa değerinin System tipi ('String', 'Boolean', 'DateTime'...), değilse None."""
        b = self.alanlar(ad).get("value")
        if b and b[0] == "Named" and b[1].startswith("System."):
            return b[1].split(".", 1)[1]
        return None

    @functools.lru_cache(maxsize=None)
    def turetilmis_mi(self, ad: str, ust: str) -> bool:
        """ad == ust ya da ad, ust'ten kalıtımla türüyor mu."""
        while ad:
            if ad == ust:
                return True
            ad = self._ham.get(ad, (None, None))[0]
        return False


@functools.lru_cache(maxsize=1)
def varsayilan() -> ModelInfo:
    return ModelInfo()
