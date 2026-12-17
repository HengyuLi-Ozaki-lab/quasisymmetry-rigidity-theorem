"""Exercise the four local inputs, excluded charts and exact rank counterexample."""
import unittest
from fractions import Fraction as Q
import math
import numpy as np
import axis_rule
import direction
import local_bounds
from witness.cylindrical import DATA, CASES


class Rule(unittest.TestCase):
    def test_derivatives(self):
        for case,n in CASES:
            h,_,a,c,_,_,_,q,_,_ = map(Q,DATA[case].split())
            x = h,a,h-6*c-2*q,a*q,n
            angle,c2,t = axis_rule.leading(*x)
            name = f"{case}-{n}"
            vec,coef,c3 = direction.asymptotic(direction.rows(name))
            np.testing.assert_allclose(vec,t,atol=3.e-13,rtol=0)
            self.assertAlmostEqual(c2,coef,10)
            self.assertAlmostEqual(angle,math.degrees(math.atan2(*vec[::-1])),10)
            ti,a2,a3 = local_bounds.coefs(name)
            for z,v in zip([*ti,a2,a3],[*t,c2,c3],strict=True):
                self.assertAlmostEqual(float(z.a),v,9)
                self.assertAlmostEqual(float(z.b),v,9)
            cr,cz,*_ = axis_rule.inputs(*x)
            self.assertAlmostEqual(cr*t[0]+n*cz*t[1],0,11)
            self.assertNotAlmostEqual(cr*t[0]-n*cz*t[1],0,5)
            self.assertAlmostEqual(math.hypot(*t),1)

    def test_other_orientations(self):
        # A purely vertical null of the quadratic term need not have positive cubic cost.
        args = 2,1,3,Q(-101,6),2
        self.assertEqual(axis_rule.inputs(*args)[1],0)
        angle,_,(x,y) = axis_rule.leading(*args)
        self.assertEqual(x,0)
        self.assertAlmostEqual(abs(y),1)
        self.assertAlmostEqual(abs(angle),90)
        # With h=a=1, n=4 and k=1, p2=7, the radial drive vanishes.
        self.assertEqual(axis_rule.leading(1,1,1,7,4)[2],(1.,0.))

    def test_chart_and_resonances(self):
        for args in [(0,1,1,7,4),(1,1,1,0,1),(1,1,0,8,4),
                     (2,2,1,0,2),(1,1,1,0,2),(1,1,1,0,3),
                     (1,1,0,1,2.5)]:
            with self.assertRaises(ValueError):
                axis_rule.leading(*args)
        # K0 may vanish away from the three pressure resonances.
        import sympy as sp
        self.assertEqual(axis_rule.inputs(sp.sqrt(6),sp.sqrt(6)/3,1,0,2)[3],0)
