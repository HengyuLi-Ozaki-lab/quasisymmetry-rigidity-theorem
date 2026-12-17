"""Cross-check the two powers, field metric and cases where the law fails."""
import unittest
import numpy as np
import direction as a
import direction_reference as ref
from paths import HERE, read

CASES = tuple(read(HERE/"witness/primitive.json"))


class Direction(unittest.TestCase):
    def test_physical_grid(self):
        for name in CASES:
            for radius in [.025, .1, .3]:
                z = a.rows(name)
                u, y = a.metric(z, radius, solution=True)
                v, other = ref.direct(name, radius)
                np.testing.assert_allclose(u, v, rtol=1e-8, atol=1e-14)
                np.testing.assert_allclose(z[:, :10] @ y, -z[:, 10:], rtol=1e-9, atol=3e-10)
                # Compare the fields themselves, not just two fitted norms.
                f = ref.sampled(radius)
                self.assertLess(np.linalg.norm(f @ (other-y))/np.linalg.norm(f @ y), 5e-8)
                # Random feasible perturbations must add their squared norm.
                n = np.linalg.svd(z[:, :10])[2][3:].T
                for v in n.T:
                    np.testing.assert_allclose((f @ y).T @ (f @ v), 0., atol=2e-11)

    def test_tube_law(self):
        r = 1.e-4
        for name in CASES:
            z = a.rows(name)
            t, c2, c3 = a.asymptotic(z)
            s, l, ang = a.principal(z, r)
            np.testing.assert_allclose([l/r**2, s/r**3], [c2, c3], rtol=3.e-5)
            # Signed rotations, inside the angular transition layer.
            for x in (-1.4, 0, .7):
                q = a.metric(z, r)
                u = np.cos(x*r)*t + np.sin(x*r)*np.array([-t[1], t[0]])
                np.testing.assert_allclose(a.penalty(q, u)/r**3, np.hypot(c3, x*c2), rtol=.003)
            self.assertLess(abs(ang - np.degrees(np.arctan2(*t[::-1]))), .001)

    def test_row_changes(self):
        p = np.array([[2., 3., .2], [1., -1., -1.], [2., 1., -2.]])
        for name in CASES:
            z = a.rows(name)
            for r in [.015, .1, .2]:
                np.testing.assert_allclose(a.metric(p@z, r), a.metric(z, r), rtol=1e-9)
            v, w = a.asymptotic(z), a.asymptotic(p@z)
            np.testing.assert_allclose(v[0], w[0])
            np.testing.assert_allclose(v[1:], w[1:])

    def test_rank_exceptions(self):
        z = a.rows()
        with self.assertRaises(ValueError):
            a.metric(np.zeros_like(z), .1)
        z[:, 11] = z[:, 10]
        with self.assertRaises(ValueError):
            a.metric(z, .1)
        z = a.rows()
        z[:, 10:] = z[:, 6:8]  # no quadratic drive even though rank D = 2
        with self.assertRaises(ValueError):
            a.asymptotic(z)
        z = a.rows()
        z[:, 9] = z[:, 3]  # cubic span grows
        with self.assertRaises(ValueError):
            a.asymptotic(z)
        for r in (0, -.2, np.inf, np.nan):
            with self.assertRaises(ValueError):
                a.metric(a.rows(), r)
