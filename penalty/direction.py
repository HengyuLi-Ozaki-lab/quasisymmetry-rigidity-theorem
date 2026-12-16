"""Cubic full-tube minimum at fixed signed magnetic-axis displacement.

This is the unconstrained minimum for the three compatibility equations.
The dimensional field value is B_axis * sqrt(d @ Q @ d), d = a/R_axis.
The small-radius expansion uses ranks checked independently by tube.py.
"""
import numpy as np
from paths import HERE, OUT, read

POWERS = np.array([0, 1, 1, 2, 2, 2, 3, 3, 3, 3])
CHANNELS = np.array([0, 1, -1, 0, 2, -2, 1, -1, 3, -3])
WEIGHTS = np.where(CHANNELS == 0, .5, .25)
GRAM = ((CHANNELS[:, None] == CHANNELS) * WEIGHTS
        * 2 / (2 + POWERS[:, None] + POWERS))


def rows(case="ITER01-3"):
    return np.array(read(HERE/"witness/primitive.json")[case]["H"], float)


def normal_form(z):
    """Normalize columns 31c, 31s and 20. Fail if this physical case changes."""
    z = np.asarray(z, float)
    if z.shape != (3, 12) or not np.isfinite(z).all():
        raise ValueError("Three rows and twelve finite columns required")
    h = z[:, [6, 7, 3]]
    if np.linalg.matrix_rank(h) != 3:
        raise ValueError("Recompute the cubic chart")
    p = np.linalg.solve(h, z)
    if np.linalg.norm(p[2, 6:10]) > 2.e-11:
        raise ValueError("The cubic columns do not span a plane")
    p[2, 6:10] = 0
    if np.linalg.matrix_rank(p[:, 10:]) != 2 or np.linalg.norm(p[2, 10:]) < 1.e-12:
        raise ValueError("The two-power law needs independent axis columns and a quadratic drive")
    return p


def asymptotic(z):
    p = normal_form(z)
    b = -p[2, 10:]
    tangent = np.array([b[1], -b[0]]) / np.linalg.norm(b)
    if tangent[0] < 0:
        tangent *= -1
    a = p[:2, 6:10]
    drive = p[:2, 10:] @ tangent
    c2 = np.linalg.norm(b)/np.sqrt(24+12*np.sum(p[2, 4:6]**2))
    c3 = np.sqrt(drive @ np.linalg.solve((a*[144, 144, 16, 16]) @ a.T, drive))
    return tangent, c2, c3


def metric(z, radius, *, solution=False):
    """Return Q. Optionally return the minimizing y per unit axis drive as well.

    Solve in the variables radius**k * y_k. Scale the two cubic constraints
    by radius**3 and the remaining row by radius**2 to avoid singular scalings.
    """
    if not np.isfinite(radius) or radius <= 0:
        raise ValueError("A positive finite radius is required")
    p = normal_form(z)
    scale = np.array([radius**3, radius**3, radius**2])
    h = p[:, :10] * scale[:, None] / radius**POWERS
    d = p[:, 10:] * scale[:, None]
    u = np.linalg.solve(GRAM, h.T)
    x = -u @ np.linalg.solve(h @ u, d)
    q = x.T @ GRAM @ x
    q = (q + q.T) / 2
    if solution:
        return q, x / radius**POWERS[:, None]
    return q


def principal(z, radius):
    """Both positive square roots and the angle in degrees of the smaller one."""
    q = metric(z, radius)
    s, v = np.linalg.eigh(q)
    angle = np.degrees(np.arctan2(v[1, 0], v[0, 0])) % 180
    return *np.sqrt(s), angle if angle <= 90 else angle - 180


def penalty(q, d):
    x = np.asarray(d)
    return np.sqrt(np.einsum("...i,ij,...j->...", x, q, x))


def report():
    print("background-n, limit angle (deg), quadratic prefactor, cubic prefactor")
    for case in read(HERE/"witness/primitive.json"):
        t, c2, c3 = asymptotic(rows(case))
        print(f"{case:9} {np.degrees(np.arctan2(*t[::-1])):10.5f} {c2:12.6f} {c3:12.6f}")
    a = rows()
    d = np.array(read(OUT/"fixed7.proof.json")["d"])
    np.testing.assert_allclose(d, asymptotic(a)[0], rtol=0, atol=5e-15)
    print("R, min, max, minimizing angle, near-null, sign-reversed (per unit d)")
    for r in [.01, .02, .05, .10, .12]:
        q = metric(a, r)
        print(*(f"{v:.8g}" for v in (r, *principal(a, r), penalty(q, d), penalty(q, d*[1, -1]))))


if __name__ == "__main__":
    report()
