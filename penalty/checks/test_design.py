"""Convex geometry, roundoff, ambiguity and calibration checks."""
from fractions import Fraction as Q
import math
import unittest
import numpy as np
import compass, query, window, reach
from rigorous import matched, labels, exact, dot, continuous
from paths import read, OUT
from envelope import load_models
from finite_reference import projected_distance


class Design(unittest.TestCase):
    @staticmethod
    def square():
        return [dict(u=[Q(1),Q(1)],l=[Q(1),Q(0)]),
                dict(u=[Q(-1),Q(1)],l=[Q(0),Q(1)])]

    def test_radius_and_unbounded_region(self):
        low,high,far=reach.radius_bounds(self.square())
        self.assertEqual(dot(far,far),2)
        self.assertLessEqual(low**2,200)
        self.assertGreaterEqual(high**2,200)
        self.assertLess(high-low,Q("1e-20"))
        with self.assertRaises(ArithmeticError):
            reach.radius_bounds(self.square()[:1])

    def test_arc_interior_and_extrema(self):
        points=[(Q(x),Q(y)) for x in [-1,0,1] for y in [-1,0,1]]
        planes=list(window.inner_planes(points))
        self.assertEqual(len(planes),4)
        for p in planes:
            self.assertEqual(window.extremum(p,Q(-1),Q(1)),0 if p!=(-1,0) else 2)
        # Endpoints can pass even when an interior angle is excluded.
        p=(Q(2),Q(0))
        self.assertEqual(window.extremum(p,Q(-1),Q(1),min),-1)
        self.assertEqual(window.extremum(p,Q(-1),Q(1),max),2)
        self.assertEqual(window.exclude([p],Q(-1,2),Q(1,2)),1)
        with self.assertRaises(ArithmeticError):
            window.exclude([p],Q(1,2),Q(1),3)
        with self.assertRaises(ArithmeticError):
            list(window.inner_planes(points[:3]))
        for x in (Q(-1,3),Q(-1,6),Q(0),Q(2,5)):
            lo,hi=window.degrees(x)
            self.assertLessEqual(lo,hi)
            self.assertLess(hi-lo,Q("1e-8"))
            self.assertAlmostEqual(float(lo),math.degrees(2*math.atan(x)),9)

    def test_calibration_after_mixing(self):
        modes=[("R",0,1),("Z",0,-1),("Z",1,-1)]
        one=[[Q(1),0,1],[0,Q(1),0]]
        two=[[Q(3),0,0],[0,Q(1),0]]
        mixture=[[(Q(a)+b)/2 for a,b in zip(x,y,strict=True)] for x,y in zip(one,two,strict=True)]
        def translation(C):
            return matched(C,modes,[0,0,Q(1,2)],[Q(1),Q(1)])[0][0]
        self.assertEqual(translation(mixture),Q(3,8))
        self.assertNotEqual(translation(mixture),(translation(one)+translation(two))/2)
        with self.assertRaises(ArithmeticError):
            matched([one[0],one[0]],modes,[0]*3,[1,2])
        # Unobserved peaks between sampled angles must be checked continuously.
        continuous([0,0,Q(1)],modes,Q(101,100))
        with self.assertRaises(ArithmeticError):
            continuous([0,0,Q(1)],modes,Q(99,100))

    def test_query_output_and_signs(self):
        doc=read(compass.INDEX)
        a,b=Q("8.187"),Q("-5.742")
        d,q,s=query.assess(doc,a,b)
        self.assertEqual(s,"feasible")
        self.assertEqual(query.assess(doc,-a,-b)[2],s)
        self.assertEqual(query.assess(doc,a,-b)[2],"excluded")
        self.assertEqual(query.assess(doc,0,0)[1]["hi"],0)
        target=query.recover(d,q)
        self.assertEqual(len(target["common_shape_mm"]),24)
        cert=exact(compass.LOCK)
        for p,z in zip(cert["terms"],load_models(cert),strict=True):
            tr=target["translation_RZ_mm_at_vertices"][p["source"]]
            modes=labels(cert["modes"])
            x=dict(zip(labels(target["free_modes"]),map(Q,target["common_shape_mm"]),strict=True))
            x["R",0,1],x["Z",0,-1]=map(Q,tr)
            self.assertEqual([dot(row,[x[m] for m in modes]) for row in z["axis"]],[a,b])
        # Strictly inside the support gap, the coarse fan must decline to decide.
        _,guess,answer=query.assess(doc,Q("4.29252"),0)
        self.assertEqual(answer,"unresolved")
        with self.assertRaises(ArithmeticError):
            query.recover(d,guess)

    def test_distance_can_be_interior(self):
        v=np.array([[0.,0.],[2.,0.],[0.,2.]])
        d,s=projected_distance(np.array([.4,.4]),v)
        self.assertEqual(len(s),3)
        self.assertAlmostEqual(d,0.,12)
        d,s=projected_distance(np.array([1.,-1.]),v)
        self.assertEqual(len(s),2)
        self.assertAlmostEqual(d,1.,12)
