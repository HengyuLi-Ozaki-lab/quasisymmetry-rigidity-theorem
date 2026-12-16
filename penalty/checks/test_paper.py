"""Bind every tabular number to its underlying record, including rounding."""
from decimal import Decimal as D, ROUND_CEILING
from fractions import Fraction
import re
import unittest
from paths import HERE, OUT, read


class Paper(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tex = (HERE/"paper/main.tex").read_text()
        cls.tables = re.findall(r"\\midrule(.*?)\\bottomrule", cls.tex, re.S)
        assert len(cls.tables) == 5

    def rows(self, n):
        body = self.tables[n - 1]
        return [[s.strip().strip("$") for s in line.split("&")]
                for line in body.strip().split(r"\\") if line.strip()]

    def compare(self, printed, value, *, up=False):
        x = D(printed)
        v = D(str(value))
        self.assertEqual(x, v.quantize(x, rounding=ROUND_CEILING if up else None),
                         f"{printed} vs {value}")

    def test_rows(self):
        H = read(HERE/"witness/primitive.json")["ITER01-3"]["H"]
        for i, row in enumerate(self.rows(1)):
            for k in (0, 1):
                for j in range(3):
                    v = Fraction(H[j][6*k + i])
                    self.compare(row[4*k+j+1], D(v.numerator)/D(v.denominator))

    def test_constants(self):
        endpoints = read(OUT/"endpoints.json")["cases"]
        tube = read(OUT/"tube.json")["cases"]
        for label, c3, c2, *cells in self.rows(2):
            name = label.replace(", ", "-").replace(" ", "")
            for cell, value in zip((c3, c2), endpoints[name]["geometric_hi"], strict=True):
                self.compare(cell, value, up=True)
            for p, cell in zip(("4", "6", "12", "32"), cells, strict=True):
                for v in tube[name]["results"][p]["polynomial_min"]:
                    self.compare(cell, v)

    def test_design(self):
        for folder, row in zip(("blind301", "blind801", "feedback14"), self.rows(3), strict=True):
            path = "decision.json" if folder == "feedback14" else "acceptance.json"
            case = read(OUT/folder/path)
            ref, p = case["rigid"]["core_mT"], case["shaped"]["core_mT"]
            for x, y in zip(row[1:], (ref, p, ref/p, case["shaped"]["outer_mT"]), strict=True):
                self.compare(x, y)

    def test_inner(self):
        data = read(OUT/"annulus/anchors.json")["records"]
        for key, row in zip(("04","06","both"), self.rows(4), strict=True):
            for x, lam in zip(row[1:], ("5/2","4","8"), strict=True):
                for v in data[key+"_"+lam]["ratio"]:
                    self.compare(x, v)

    def test_fixed_budget(self):
        record = read(OUT/"annulus/ablation.json")
        data = record["fixed"]["4"]
        for key, row in zip(("no_rows", "zero", "P", "reverse"), self.rows(5), strict=True):
            item = data[key]
            for x, field in zip(row[1:3], ("observations", "zero_core"), strict=True):
                for v in item[field]:
                    self.compare(x, v)
            for v in item["free_threshold"]["mT"]:
                self.compare(row[3], D(v)*1000)
        interval = read(OUT/"annulus/edge.json")["infimum"]
        self.assertEqual(interval, record["pure"]["infimum"])
        for endpoint in interval:
            self.assertIn(endpoint, self.tex)
        for bound in data["P"]["free_threshold"]["mT"]:
            self.assertIn(str(D(bound)*1000).rstrip("0"), self.tex)
