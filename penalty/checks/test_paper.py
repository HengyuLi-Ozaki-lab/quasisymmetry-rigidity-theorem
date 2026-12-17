"""Compare both printed tables and quantitative text with numerical records."""
from decimal import Decimal as D
import re
import unittest
from paths import HERE, OUT, read
from direction import rows, asymptotic, metric, penalty
from rigorous import exact
from finite import gap
from envelope import load_models


class Paper(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.paper = HERE/"paper"
        cls.first = (cls.paper/"main.tex").read_text()
        cls.article = (cls.paper/"article.tex").read_text()
        cls.tex = "\n".join(p.read_text() for p in sorted(cls.paper.glob("*.tex")))
        cls.tables = re.findall(r"\\midrule(.*?)\\bottomrule", cls.tex, re.S)
        assert len(cls.tables) == 2

    def cells(self, n):
        body = self.tables[n - 1]
        return [[s.strip().strip("$") for s in line.split("&")]
                for line in body.strip().split(r"\\") if line.strip()]

    def compare(self, printed, value):
        x = D(printed)
        v = D(str(value))
        self.assertEqual(x, v.quantize(x), f"{printed} vs {value}")

    def test_front_matter_and_figures(self):
        self.assertIn("11pt,a4paper,onecolumn]{article}", self.first)
        title = re.search(r"\\title\{(.+?)\}", self.first).group(1).replace(r"\\", " ")
        self.assertIn("pdftitle={"+title+"}",self.first)
        self.assertIn('title: "'+title+'"',(HERE/"CITATION.cff").read_text())
        figures = re.findall(r"\\includegraphics\[.*?\]\{(.+?)\}", self.tex)
        self.assertEqual(len(figures),4)
        self.assertEqual(set(figures),{"figures/"+p.name for p in (self.paper/"figures").glob("*.pdf")})
        for path in figures:
            self.assertTrue((self.paper/path).read_bytes().startswith(b"%PDF-"))
        cites = {key for grp in re.findall(r"\\(?:online)?cite\{(.*?)\}",self.tex)
                 for key in grp.split(",")}
        keys = set(re.findall(r"@\w+\{([^,]+),",(self.paper/"references.bib").read_text()))
        self.assertEqual(cites, keys)
        bbl = (self.paper/"main.bbl").read_text()
        labels = re.findall(r"\\bibitem(?:\[.*?\])?\s*\{([^{}]+)\}",bbl,re.S)
        self.assertCountEqual(labels,keys)
        self.assertEqual(len(keys),40)
        self.assertIn(r"\href{https://arxiv.org/abs/2612.27180}{arXiv:2612.27180}",bbl)
        self.assertIn(r"Theorem~1.2 of Ref.~\cite{qsr}",self.article)
        self.assertNotIn("ITER01",self.tex)
        self.assertNotIn("/blob/",bbl)

    def test_reference_boundary_and_profiles(self):
        """Check the unperturbed shape, common profile tables and dimensional scales."""
        import math
        import numpy as np
        scales = read(HERE/"data/normalization.json")
        response = read(HERE/"data/e4_response_n3_M18.json")
        self.assertEqual((response["L"],response["M"]), (36,18))
        for key,printed in (("Psi","119.5"),("R_ax","6.34"),("B_ax","5.66")):
            self.assertEqual(scales[key],response[key])
            self.compare(printed, scales[key])
            self.assertIn(printed,self.article)
        scale = math.sqrt(scales["Psi"]/(math.pi*scales["B_ax"]))/scales["R_ax"]
        self.compare("0.409",scale)
        self.compare("0.324",math.sin(.33))
        for item in ("0.324", "0.409", "6.2 m", "2.0 m", "640 kPa", "15 MA"):
            self.assertIn(item,self.article)
        for item in (r"6.2+2.0\cos(\vartheta+0.33\sin\vartheta)",r"-3.4\sin\vartheta"):
            self.assertIn(item,self.tex)

        # The clockwise label is the negative of the VMEC poloidal angle.
        t = np.arange(1024)*2*np.pi/1024
        tables = {}
        paths = sorted(OUT.glob("**/input.json"))
        self.assertEqual(len(paths),7)
        for path in paths:
            with self.subTest(case=path.relative_to(OUT)):
                inp = read(path)
                meta = read(path.parent/"summary.json")
                trim = meta["final"]["trim_m"][0]
                def series(terms, trig):
                    return sum(c["value"]*trig(-c["m"]*t)
                               for c in inp[terms] if c["n"] == 0)
                r = series("rbc",np.cos)-trim
                z = series("zbs",np.sin)
                np.testing.assert_allclose(r,6.2+2*np.cos(t+.33*np.sin(t)),rtol=0,atol=1e-11)
                np.testing.assert_allclose(z,-3.4*np.sin(t),rtol=0,atol=1e-11)
                self.compare("1.7",(z.max()-z.min())/(r.max()-r.min()))
                self.compare("0.324",(r.max()+r.min()-2*r[z.argmax()])/(r.max()-r.min()))
                self.assertEqual(inp["phiedge"],scales["Psi"])
                self.assertEqual(inp["curtor"],15e6)
                self.assertEqual(inp["pres_scale"],1)
                self.assertAlmostEqual(inp["am_aux_f"][inp["am_aux_s"].index(0)],640e3,delta=0.01)
                self.assertEqual(inp["am_aux_f"][inp["am_aux_s"].index(1)],0)
                self.assertEqual(inp["ac_aux_f"][inp["ac_aux_s"].index(1)],15e6)
                grid = inp["ns_array"][-1]
                profile = [inp[k] for k in ("am_aux_s","am_aux_f","ac_aux_s","ac_aux_f")]
                self.assertEqual(tables.setdefault(grid,profile),profile)
        self.assertEqual(set(tables),{301,801})


    def test_design(self):
        for folder, row in zip(("blind301", "blind801", "feedback14"), self.cells(1), strict=True):
            path = "decision.json" if folder == "feedback14" else "acceptance.json"
            case = read(OUT/folder/path)
            self.assertIn("DESC" if folder=="feedback14" else folder[-3:],row[0])
            ref, p = case["rigid"], case["shaped"]
            r,v = ref["core_mT"],p["core_mT"]
            for x,y in zip(row[1:], (r,v,r/v,ref["outer_mT"],p["outer_mT"]), strict=True):
                self.compare(x,y)
            self.assertGreater(ref["outer_mT"],10)
            self.assertLess(p["outer_mT"],10)
        for folder, c, o in (("core301","2.29","25.73"),("shell301","6.87","10.43")):
            z=read(OUT/folder/"acceptance.json")
            self.compare(c,z["core_mT"])
            self.compare(o,z["outer_mT"])
            self.assertIn(f"({c},{o})",self.article)
            self.assertGreater(z["outer_mT"],10)

    def test_current_and_limit(self):
        for folder,arm,current in (("blind301","rigid","5.83"),("blind301","shaped","23.7"),
                                   ("blind801","rigid","9.98"),("blind801","shaped","38.8"),
                                   ("check801","shaped","9.64")):
            a=read(OUT/folder/arm/"resonance.json")["aligned"]
            self.compare(current,D(str(a["maximum_Am2"]))/1000)
            self.assertIn(current,self.article)
        trial=read(OUT/"check801/acceptance.json")
        self.compare("3.94",trial["gain"])
        self.compare("1.34",trial["shaped"]["core_mT"])
        self.assertIn("0.601",self.article)

    def test_local_rule(self):
        m = rows()
        t,c2,c3 = asymptotic(m)
        q = metric(m,.1)
        for printed,v in (("7.41",c2),("6.71",c3),("0.91",c3/c2),
                          ("-0.701",t[1]/t[0]),("8.187",10*t[0]),("-5.742",10*t[1]),
                          ("0.00628",penalty(q,t)),("0.115",penalty(q,t*[1,-1]))):
            self.compare(printed,v)
            self.assertIn(printed,self.tex)

    def test_directional_design(self):
        cert = read(OUT/"reach.json")["bounds"]
        fan = read(OUT/"compass.json")["examples"]
        for end in ("lo","hi"):
            self.compare("10.254",cert[f"best_{end}_mm"])
            self.compare("99.07",100*D(cert[f"fraction_{end}"]))
            for axis,limit in (("P","10.16"),("R","4.29"),("Z","3.17")):
                self.compare(limit,fan[axis][f"mm_{end}"])
        plus = read(OUT/"fixed7.hull.json")
        self.assertGreater(10*D(plus["lower"]),D(".570"))
        self.assertLess(10*D(plus["shaped_hi"][0]),D(".571"))
        self.assertGreater(10*D(read(OUT/"flipped_all.hull.json")["lower"]),D("2.29"))
        all_models=read(OUT/"handedness.json")["min_outer"][0]
        self.assertEqual(len(all_models["names"]),7)
        self.assertGreater(D(all_models["outer_lo_mT"]),D("10.36"))
        for printed in ("99.07","10.16","2.78"):
            self.assertIn(printed,self.first)
            self.assertIn(printed,self.article)
        for printed in ("10.254","-37.3","-30.7","-37.5","-30.6"):
            self.assertIn(printed,self.article)

    def test_inverse_budget(self):
        z = rows()
        t, _, _ = asymptotic(z)
        # Synthetic budgets in tesla, using rounded scales from Sec. 3.
        r_axis, b_axis = 6.34, 5.66
        for radius in (.05,.1):
            q = metric(z,radius)
            for direction in (t,t*[1,-1]):
                for budget in (1.e-6,1.e-5):
                    limit = r_axis*budget/(b_axis*penalty(q,direction))
                    def field(factor):
                        return b_axis*penalty(q,direction*(factor*limit/r_axis))
                    self.assertAlmostEqual(field(1)/budget,1,places=11)
                    self.assertLess(field(.999),budget)
                    self.assertGreater(field(1.001),budget)

    def test_exclusion_margins(self):
        joint, *separate = read(OUT/"handedness.json")["min_outer"]
        self.assertCountEqual([p["names"] for p in separate],[[k] for k in joint["names"]])
        for rows, lo, margin in (([joint],"10.36","0.86"),(separate,"10.08","0.58")):
            self.assertTrue(all(p["excluded"] for p in rows))
            self.assertGreater(min(D(p["outer_lo_mT"]) for p in rows), D(lo))
            self.assertEqual(D(lo)-D("9.50"),D(margin))
            for text in (lo,margin):
                self.assertIn(text+" mT",self.article)

    def test_spectrum_distance(self):
        cert=exact(OUT/"fixed7.proof.json")
        self.assertEqual(cert["terms"][0]["source"],"vm601")
        data=load_models(cert)
        for arm,value in (("shaped",78),("rigid",201)):
            ref=exact(OUT/"blind801"/arm/"summary.json")
            for end in gap(data,ref):
                self.compare(str(value),D(end.numerator)/D(end.denominator))
            self.assertIn(str(value)+r"\,\mu",self.article)

    def test_fixed_budget(self):
        record = read(OUT/"annulus/ablation.json")
        data = record["fixed"]["4"]
        for key, row in zip(("no_rows", "zero", "P", "reverse"), self.cells(2), strict=True):
            for v in data[key]["free_threshold"]["mT"]:
                self.compare(row[1], D(v)*1000)
                if key == "no_rows":
                    self.assertEqual(D(v),0)
        interval = read(OUT/"annulus/edge.json")["infimum"]
        self.assertEqual(interval, record["pure"]["infimum"])
        self.assertTrue(D("9.1707")<D(interval[0])<=D(interval[1])<D("9.1708"))
        self.assertIn("9.1707",self.tex)
        self.assertIn("9.1708",self.tex)
