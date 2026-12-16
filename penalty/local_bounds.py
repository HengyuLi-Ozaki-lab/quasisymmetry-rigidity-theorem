"""Interval enclosures of the two asymptotic constants and the selected direction.

The input is the algebraic record. Invert the two-by-two cubic operator on
its image by choosing the first two cubic columns as a basis, without SVD.
"""
from paths import OUT, read
from rigorous import Q, require, exact, up_sqrt, outward
from tube import I, box, rows, divide, lower_sqrt, dot, det, size, SOURCE


def root(x):
    require(x.a > 0, "strictly positive interval required")
    return I(lower_sqrt(x.a),up_sqrt(x.b,38))


def coefs(name):
    z, w, short, sigma = rows(name)
    b = [-s for s in short[10:]]
    length = root(dot(b,b))
    sign = b[1].sign()
    require(sign != 0 and sigma > 0, "nonzero component for these cases")
    t = [divide(b[1]*sign, length), divide(-b[0]*sign, length)]
    c2 = divide(length,root(I(24)+12*dot(short[4:6],short[4:6])))
    # Coordinates of a vector v in [31c,31s,20] by Cramer's rule.
    basis = [[row[k] for k in (6,7,3)] for row in z]
    den = det(basis)
    def coefficients(v):
        return [divide(det([[t if j == k else x for j,x in enumerate(row)]
                           for row,t in zip(basis,v,strict=True)]),den) for k in (0,1)]
    u = coefficients([dot(row[10:], t) for row in z])
    j,k = zip(*(coefficients([row[m] for row in z]) for m in (8,9)))
    a, b, c = I(144)+16*dot(j,j), 16*dot(j,k), I(144)+16*dot(k,k)
    value = c*u[0]*u[0] - 2*b*u[0]*u[1] + a*u[1]*u[1]
    c3 = root(divide(value,a*c-b*b))
    return t, c2, c3


def ray_error():
    t, _, _ = coefs("ITER01-3")
    d = exact(OUT/"fixed7.proof.json")["d"]
    length = root(I(sum(v*v for v in d)))
    return up_sqrt(sum(size(ti-divide(I(v),length))**2 for ti,v in zip(t,d,strict=True)))


def interval(v):
    return outward(v.a,False,10),outward(v.b,True,10)


def check():
    for name in read(SOURCE):
        t,c2,c3=coefs(name)
        require(all(0<=x.b-x.a<Q("1e-25") for x in [*t,c2,c3]), "interval widths")
        print(name, "c2", *interval(c2), "c3", *interval(c3), "c3/c2", *interval(divide(c3,c2)))
    delta=ray_error()
    require(delta<Q("1e-14"), "axis direction")
    print("PASS normalized ray error bound",outward(delta,True,20))


if __name__ == "__main__":
    check()
