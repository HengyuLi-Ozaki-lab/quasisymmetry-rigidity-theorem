"""Off-axis extrapolation: exact identities, counterexamples and decision boundaries."""
import unittest
from analytic_price import (least,name_input,validate,constrained,DEST,read,Q,F,ONE,ZERO,
              kernel,Pair)
from analytic_cover import ratio
from analytic_joint import matrices,polynomial,curve,small
from anchored import anchored,claim,prepare,fit_pair
from anchor_cover import inspect


class AnalyticTests(unittest.TestCase):
    def test_kernel(self):
        # Explicit series for values and mixed derivatives at off-interval points.
        x=Pair(F(-7,6),1);y=Pair(F(3,8),0,1)
        u=Pair(1);v=Pair(1);a=x;b=y
        s=F(1,16)
        total=u
        for j in range(1,71):
            total=total+a*b*s**j
            u,a=a,2*x*a-u
            v,b=b,2*y*b-v
        calculated=kernel(x,y,s)
        for t in ["b","x","y","w"]:
            self.assertLess(abs(getattr(total,t)-getattr(calculated,t)),F(1,10**58))
        self.assertEqual(kernel(F(1),F(-1),s),1/(1+s))

    def test_blank_and_validation(self):
        d=name_input("P")
        for r in ([".01"],[".01",".01"],["0",".2"],[".2",".1"],[".1","1.2"]):
            with self.assertRaises(ArithmeticError):validate({**d,"r":r},Q(4))
        for lam in (Q(1),Q(19,11),Q(0)):
            with self.assertRaises(ArithmeticError):validate(d,lam)
        with self.assertRaises(ArithmeticError):validate({**d,"axis":[0,0,0]},Q(4))
        with self.assertRaises(ArithmeticError):validate({**d,"convention":"unsigned"},Q(4))
        d["axis"]=[0,0]
        d["observations"]=[[0]*7 for _ in d["r"]]
        a=least(d,Q(4))
        self.assertIsNone(a["fit_over_invisible"])
        self.assertEqual(Q(a["fit"][1]),0)
        self.assertEqual(constrained(d,Q(4),0)["status"],"zero")

    def test_minimum_and_sensitivity(self):
        d=name_input("P")
        a=least(d,Q(4))
        self.assertGreater(Q(a["fit"][0]),5*Q(a["invisible"][1]))
        d["bounds"]=dict(M=0,chi=0,surface=[0]*len(d["r"]))
        b=least(d,Q(4))
        self.assertEqual(b["status"],"inconsistent")
        d["bounds"]["M"]=a["fit"][1]
        self.assertEqual(least(d,Q(4))["status"],"feasible_relaxation")
        d["bounds"]["M"]=0
        d["bounds"]["surface"]=[1]*len(d["r"])
        self.assertEqual(least(d,Q(4))["status"],"unresolved")
        d["bounds"]["chi"]=-1
        with self.assertRaises(ArithmeticError):least(d,Q(4))
        self.assertEqual(constrained(d,Q(4),0)["status"],"axis_infeasible")
        self.assertEqual(constrained(d,Q(4),1)["status"],"zero")
        self.assertLess(Q(least(name_input("rigid"),Q(4))["fit_over_invisible"][1]),1)

    def test_single_and_joint(self):
        d=name_input("P")
        v,x,y,p,J=matrices(d)
        a=polynomial(v,x,p,J,12)
        b=polynomial(v,x,p,J,13)
        self.assertGreater(curve(a,Q(5,2)).a,Q(least(d,Q(5,2))["fit"][1]))
        self.assertLess(2*curve(b,Q(5,2)).b,Q(least(d,Q(5,2))["fit"][0]))
        # Neither of these two explicit polynomials passes the unused signed observation.
        for c in (a,b):
            z=small(v,c,d)
            self.assertGreater(Q(z["3/50"]["residual_uT"][0]),269)
        rows=read(DEST/"continuum.json")["proof"]["P"]["cover"]
        self.assertGreater(ratio(rows,0,0,0),4)
        with self.assertRaises(ArithmeticError):ratio(rows,-1,0,0)
        self.assertEqual(ratio(rows,0,0,1),0)

    def test_anchor(self):
        d=anchored("06")
        for r in (["0"],[d["r"][0]],[],[".01",".01"]):
            with self.assertRaises(ArithmeticError):prepare({**d,"extra_r":r},Q(4))
        a,b=fit_pair(d,Q(4))
        self.assertGreater(b["norm"].a,58*a["norm"].b)
        self.assertEqual(claim(d,Q(4),0)["status"],"infeasible")
        self.assertEqual(claim(d,Q(4),b["norm"].b)["status"],"zero")
        v=read(DEST/"anchors.json")["records"]["06_4"]["demo"]
        ans=claim(d,Q(4),Q(v["M"]),0,[0],Q(v["tau"]))
        self.assertEqual(ans["RMS"],v["RMS"])
        with self.assertRaises(ArithmeticError):claim(d,Q(4),Q(1),err=[])
        with self.assertRaises(ArithmeticError):claim(d,Q(4),Q(1),chi=-1)

    def test_global_threshold(self):
        d=anchored("06");a=read(DEST/"edge.json")
        u=a["rows"]+read(DEST/"anchor_cover.json")["rows"][1:]
        self.assertLess(Q(a["infimum"][1]),10)
        self.assertGreater(Q(inspect(d,u,Q(9))["RMS_lo"]),0)
        self.assertEqual(Q(inspect(d,u,Q(10))["RMS_lo"]),0)
        self.assertEqual(Q(inspect(d,u,Q(2),inner=Q(1))["RMS_lo"]),0)
        with self.assertRaises(ArithmeticError):inspect(d,u[1:],1)
        with self.assertRaises(ArithmeticError):inspect(d,u[:-1],1)
        with self.assertRaises(ArithmeticError):inspect(d,u,0)
        v=read(DEST/"ablation.json")
        self.assertTrue(all(all(row["controls"].values()) for row in v["fixed"].values()))
        self.assertEqual(v["pure"]["infimum"],a["infimum"])
