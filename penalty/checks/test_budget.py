"""Open scale interval, errors at the intercepts, and nominal-cost degeneracy."""
import unittest
from fractions import Fraction as Q
from budget import bound, simple, displayed
from paths import OUT, read


class JointErrors(unittest.TestCase):
    def test_intercepts(self):
        # Each affine cell dominates the clipped formula on the three vertices
        # of its positive triangle. The formula vanishes outside the triangle.
        record = read(OUT/"annulus/edge.json")["results"]["2"]
        self.assertGreaterEqual(Q(record["additional_inner_uT"]), Q("14.42897"))
        self.assertGreaterEqual(Q(record["additional_chi"]), Q("1.12107"))
        self.assertGreaterEqual(bound(2,0,0), Q(".637479"))
        for e in (0, Q("14.42897")/2, Q("14.42897"), 20):
            for chi in (0, Q("1.12107")/2, Q("1.12107"), 2):
                self.assertLessEqual(simple(chi,e),bound(2,chi,e))
                self.assertLessEqual(displayed(chi,e),simple(chi,e))

    def test_limits(self):
        self.assertEqual(bound(10,0,0),0)
        self.assertEqual(simple("1.12107",0),0)
        self.assertEqual(simple(0,"14.42897"),0)
        for args in [(0,0,0),(1,-1,0),(1,0,-1)]:
            with self.assertRaises(ArithmeticError):
                bound(*args)
