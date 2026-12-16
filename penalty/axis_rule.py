"""Local curvature-torsion rule, using derivatives of a circular reference.

All derivatives use dimensionless cylindrical coordinates x=R/Rax-1,
z=Z/Rax and pressure mu_0 p/Bax^2. The toroidal angles and field
components have the orientations specified in the article.
"""
import argparse
from math import hypot, sqrt, isfinite, degrees, atan2
from fractions import Fraction as F


def inputs(h, a, mixed, pressure_zz, n):
    """The drive and three angular weights multiplied by iota where needed.

    All results are rational for rational input. The W_z and -W_x convention
    fixes the sign of twist. No division by a component of the drive.
    """
    if not isinstance(n, int) or n < 2 or min(h,a) <= 0:
        raise ValueError("Require integer n >= 2 and h, a > 0")
    delta = h-a
    m = n*n
    o2 = h*a
    if m in (o2, 4*o2, 9*o2):
        raise ValueError("Pressure resonance through order three. Use the full system")
    cr = 2*(pressure_zz+(2*a-h)*mixed+a*delta*(h*(h+a)-1)) - m*(1+3*a*delta)
    cz = 2*mixed+delta*(o2-2*m)
    k0 = (3*h-a)*o2-(h+a)*m
    kc = delta*(3*o2-m)
    ks = 2*n*delta
    return cr, cz, o2, k0, kc, ks


def leading(h, a, mixed, pressure_zz, n):
    """Return angle, leading prefactor c2 and normalized signed direction.

    The cubic rank, axis rank and applicability of this regular chart must
    be checked separately. This routine does not assume finite-amplitude
    validity or compute the cubic prefactor.
    """
    numbers = inputs(*(F(x) for x in (h,a,mixed,pressure_zz)), n)
    cr, cz, i2, k0, kc, ks = numbers
    if k0 == 0:
        raise ValueError("The y20 chart vanishes. Recompute the eliminations")
    if cr == 0 and cz == 0:
        raise ValueError("The quadratic drive vanishes")
    s = 1 if (cz>0 or (cz==0 and cr<0)) else -1
    length = hypot(n*cz,cr)
    t = (s*n*float(cz)/length, -s*float(cr)/length)
    c2 = (n*n-1)*length*sqrt(float(i2/(24*k0**2+12*(kc**2+i2*ks**2))))
    if not all(map(isfinite,(*t,c2))):
        raise ValueError("Cannot represent input range in floating point")
    return degrees(atan2(*t[::-1])), c2, t


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("h", help="-d_x(B_Z/B_phi)")
    p.add_argument("a", help="d_z(B_R/B_phi)")
    p.add_argument("mixed", help="d_xz(B_R/B_phi)")
    p.add_argument("pressure_zz", help="d_zz(mu_0 p/B_axis^2)")
    args = p.parse_args()
    theta,c,t = leading(args.h,args.a,args.mixed,args.pressure_zz,args.n)
    print(f"direction (R,Z) = ({t[0]:.9f}, {t[1]:.9f})")
    print(f"angle = {theta:.5f} degrees, c2 = {c:.6g}")
    print("Conditional on the rank and regularity assumptions in the paper.")
