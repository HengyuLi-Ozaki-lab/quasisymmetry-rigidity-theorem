"""Third-order compatibility of the nonconstant Pinney branch with constant torsion offset."""

import sympy as sp
from sympy.polys.rings import ring
from functools import lru_cache

R, u, v, X, Y, es, cs, Ms, ps, aa, bb, dd, aa3, bb3, cc3, dd3, nn, ts = ring(
    "u,v,X,Y,e,c,M,p,a,b,d,A,B,C,D,n,t", sp.QQ
)
one = R.one
zero = R.zero


def inv(var):
    i = R.gens.index(var)
    m = [0] * R.ngens
    m[i] = -1
    return R.from_dict({tuple(m): sp.QQ.one})


def rows_twist(c, M, t, ic):
    e, ie = one, one
    iu = inv(u)

    @lru_cache(None)
    def vp(n):
        return (M * u - u * u - c * c) ** (n // 2) * v ** (n % 2)

    def red(poly, order=4):
        base = {}
        extra = {}
        for m, co in poly.items():
            if m[2] + m[3] > order:
                continue
            if m[1] < 2:
                base[m] = co
            else:
                new = m[:1] + (0,) + m[2:]
                extra.setdefault(m[1], {})[new] = co
        return R.from_dict(base) + sum(
            (R.from_dict(tab) * vp(n) for n, tab in extra.items()), zero
        )

    def D(poly):
        return red(2 * v * poly.diff(u) + (M - 2 * u) * poly.diff(v))

    def j(poly):
        return red(e * (c * Y * poly.diff(X) - ic * X * poly.diff(Y)))

    def hom(poly, n):
        return R.from_dict({m: co for m, co in poly.items() if m[2] + m[3] == n})

    def iy(poly):
        return R.from_dict(
            {
                m[:3] + (m[3] + 1,) + m[4:]: co / sp.QQ(m[3] + 1)
                for m, co in poly.items()
            }
        )

    def dot(a, b):
        return red(
            a[0] * b[0]
            + (M - u) * ic**2 * a[1] * b[1]
            - v * ic * (a[1] * b[2] + a[2] * b[1])
            + u * a[2] * b[2],
            3,
        )

    lam = 2*t
    p = ps
    r = c**2*(p-2)
    K = M*p*ic+M*lam*ic**2/2 + lam**2*ic/2 + 3*lam
    c1 = -(lam + K) / 2
    P = p * X * X + r * Y * Y
    psi = -e * (ic * X * X + c * Y * Y) / 2
    m2 = aa * X**2 + bb * X * Y + dd * Y**2
    f3 = aa3 * X**3 + bb3 * X**2 * Y + cc3 * X * Y**2 + dd3 * Y**3
    Im = 1 + X + m2 + P + c1 * psi + f3
    im = red(1 + X + X * X + X**3 - m2 - 2 * X * m2, 3)

    # An embedded point has tangent displacement T and normal label vector (U,V).
    # The body connection contains the constant torsion offset.
    def terms(T, U, V):
        fs = [1 + D(T) - U,
              D(U) - c*V + u*T + t*(v*ic*U-u*V),
              D(V) + ic*U + v*ic*T + t*((M-u)*ic**2*U-v*ic*V)]
        fx = [T.diff(X), U.diff(X), V.diff(X)]
        fy = [T.diff(Y), U.diff(Y), V.diff(Y)]
        jf = [j(T), j(U), j(V)]
        bt = [red(im * red(Im * i + h, 3), 3) for i, h in zip(fs, jf)]
        bs, bx, by = [dot(bt, A) for A in (fs, fx, fy)]
        m = red(
            sum(
                (
                    fs[i]
                    * (
                        fx[(i + 1) % 3] * fy[(i + 2) % 3]
                        - fx[(i + 2) % 3] * fy[(i + 1) % 3]
                    )
                    for i in range(3)
                ),
                zero,
            ),
            3,
        )
        return bs, bx, by, m

    # Build embedding jets in increasing order.  The target covectors have
    # transverse terms lambda*(-Y,X)/2 and K*X^2*dY/2.
    T = zero
    U = X
    V = Y
    bs, bx, by, m = terms(T, U, V)
    T = red((X * (-lam * Y / 2 - hom(bx, 1)) + Y * (lam * X / 2 - hom(by, 1))) / 2)
    bs, bx, by, m = terms(T, U, V)
    U += red((hom(bs, 2) - c1 * psi) / 2)
    bs, bx, by, m = terms(T, U, V)
    V += iy(-X - hom(m, 1))
    bs, bx, by, m = terms(T, U, V)
    H = hom(by.diff(X) - bx.diff(Y), 1)
    C2 = red(-iu * ic * ie * H.diff(Y) / 2)
    V += C2 * X * X
    bs, bx, by, m = terms(T, U, V)
    assert hom(by.diff(X) - bx.diff(Y), 1) == K * X
    T += red((-X * hom(bx, 2) + Y * (K * X * X / 2 - hom(by, 2))) / 3)
    bs, bx, by, m = terms(T, U, V)
    assert hom(bx, 2) == 0 and hom(by, 2) == K * X * X / 2
    U += hom(bs, 3) / 2
    bs, bx, by, m = terms(T, U, V)
    V += iy(m2 - hom(m, 2))
    bs, bx, by, m = terms(T, U, V)
    assert hom(bs, 3) == zero and hom(m, 2) == m2
    H = hom(by.diff(X) - bx.diff(Y), 2)
    target2 = red(lam * m2 - c1 * P - nn * psi)
    diff = red(H - target2)
    # The remaining normal displacement (0,C3 X^3) changes the XY
    # coefficient by 6*e*c*u*C3.  It does not change the Y^2 coefficient.
    C3 = red(-diff.diff(X).diff(Y) * iu * ic * ie / 6)
    ry = diff.diff(Y).diff(Y) / 2
    rx = red(diff.diff(X).diff(X) / 2 + 3 * u * D(C3) + 6 * e * v * C3)
    # Put the last displacement back into the physical embedding, and verify
    # that direct contraction gives the same two residuals and zero mixed term.
    bs_final, bx_final, by_final, m_final = terms(T, U, V + C3 * X**3)
    assert hom(bs_final, 3) == zero and hom(m_final, 2) == m2
    actual = hom(by_final.diff(X) - bx_final.diff(Y), 2) - target2
    assert red(actual) == rx * X**2 + ry * Y**2

    def rows(poly):
        terms = {}
        for m, co in poly.items():
            terms.setdefault(m[:2], {})[(0, 0) + m[2:]] = co
        return [
            (ij, sp.factor(R.from_dict(f).as_expr())) for ij, f in sorted(terms.items())
        ]

    rr = [
        (label, ij, coef)
        for label, poly in [("Y", ry), ("X", rx)]
        for ij, coef in rows(poly)
    ]
    return {(label, ij): coefficient for label, ij, coefficient in rr}


@lru_cache(None)
def profiles():
    rows = rows_twist(cs, Ms, ts, inv(cs))
    c,M,t,p,a,b,d,A,B,C,D,n = sp.symbols("c M t p a b d A B C D n")
    modes = [("Y",(0,0)),("Y",(1,0)),("X",(0,0)),("X",(1,0))]
    coeff, rhs = sp.linear_eq_to_matrix([rows[key] for key in modes],[A,C,a,n])
    assert sp.cancel(coeff.det()+24*M/c**2)==0
    pressure = sp.Rational(1,2)-t/c-M*t**2/(2*c**2)
    assert sp.cancel(rows["X",(-1,0)] - 4*c*(p-pressure)) == 0
    assert sp.cancel(rows["X",(-2,0)] + t**2*rows["X",(-1,0)]) == 0
    assert sp.cancel(rows["Y",(0,1)] - 3*(D-c**2*(B-3*b))/c**2) == 0
    vals = [sp.factor(val.subs(p,pressure)) for val in coeff.inv()*rhs]
    sub = dict(zip((A,C,a,n),vals))
    sub.update({p:pressure, D:c**2*(B-3*b)})
    assert all(sp.cancel(value.subs(sub, simultaneous=True))==0 for value in rows.values())
    return pressure, *vals

if __name__ == "__main__":
    for name, value in zip(("P00","A3","C3","m20","n"),profiles()):
        print(name, value)
