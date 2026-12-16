"""Certified orientation ranges at exactly 10 mm. All tests use fractions.

The free shaping coefficients may be reoptimized for each direction.
Within a direction they must work at all radii and for every response mixture.
"""
from fractions import Fraction as Q
from compass import cross, validate, parse, check as verify_fan, package
from paths import OUT
from rigorous import exact, require


def convex_hull(points):
    """Counterclockwise extreme vertices by monotone chains."""
    xy = sorted(set(map(tuple, points)))
    def chain(coords):
        result = []
        for c in coords:
            while len(result) > 1:
                a,b = result[-2:]
                if cross((b[0]-a[0], b[1]-a[1]), (c[0]-b[0], c[1]-b[1])) > 0:
                    break
                result.pop()
            result.append(c)
        return result[:-1]
    hull = chain(xy) + chain(reversed(xy))
    require(len(hull) >= 3, "degenerate inner polygon")
    return hull


def inner_planes(vertices):
    """Half-planes l.q <= 1 bounding the convex hull of feasible points."""
    h = convex_hull(vertices)
    for a,b in zip(h, h[1:] + h[:1], strict=True):
        det = cross(a,b)
        require(det > 0, "origin not interior")
        yield (b[1]-a[1])/det, (a[0]-b[0])/det


def extremum(normal, s, t, choose=min):
    """Extremum of (1+u^2)(1-l.q(u)) over the rational interval [s,t]."""
    x,y = normal
    a = 1+x
    candidates = [s, t]
    if a and s < y/a < t:
        candidates.append(y/a)
    return choose((a*u-2*y)*u+1-x for u in candidates)


def exclude(planes, s, t, depth=18):
    """Cover a closed interval with subintervals each outside a support."""
    if any(extremum(p, s, t, max) < 0 for p in planes):
        return 1
    require(depth > 0, "unresolved arc outside necessary interval")
    m = (s+t)/2
    return exclude(planes,s,m,depth-1) + exclude(planes,m,t,depth-1)


def atan_bounds(x):
    """Adjacent partial sums of the alternating series."""
    require(abs(x) < Q(1,2), "argument outside verifier range")
    a = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(14))
    b = a + x**29/29
    return min(a,b), max(a,b)


def degrees(u):
    """Interval for 2 atan(u) in degrees, using Machin's identity."""
    a,b = atan_bounds(Q(1,5))
    c,d = atan_bounds(Q(1,239))
    f,g = 16*a-4*d, 16*b-4*c
    values = [360*x/pi for pi in (f,g) for x in atan_bounds(u)]
    return min(values),max(values)


def check(raw, points):
    extra = [validate(raw, item) for item in exact(OUT/"window.json")["additional"]]
    require(len(extra) == 4, "incomplete angular witnesses")
    pts = list(points) + extra
    all_signs = lambda vectors: [(k*x,k*y) for x,y in vectors for k in (1,-1)]
    inside = list(inner_planes(all_signs(z["u"][:2] for z in pts)))
    outside = all_signs(z["l"] for z in pts)
    # For a_R >= 0, choose -1 <= u <= 1. Increasing u increases the angle.
    l,s,t,r = map(Q, ("-.339454", "-.337509", "-.274507", "-.273570"))
    require(-1 < l < s < t < r < 1, "interval order")
    require(Q("-37.5") < degrees(l)[0] and degrees(r)[1] < Q("-30.6"),
            "wrong necessary angle rounding")
    require(degrees(s)[1] < Q("-37.3") and degrees(t)[0] > Q("-30.7"),
            "wrong sufficient angle rounding")
    require(all(extremum(p,s,t) >= 0 for p in inside), "inner arc not feasible")
    num = exclude(outside,Q(-1),l) + exclude(outside,r,Q(1))
    print("10 mm angle (deg, modulo 180): [-37.3,-30.7] feasible,",
          "outside (-37.5,-30.6) excluded.", len(inside), "edges,", num, "excluded intervals.")


if __name__ == "__main__":
    raw = package()
    check(raw, [parse(z) for z in verify_fan(raw)["inner"]])
