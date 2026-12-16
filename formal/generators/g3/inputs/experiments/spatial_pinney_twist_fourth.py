"""Fourth-order full-profile metric certificate for constant torsion offsets."""

from spatial_pinney_twist import profiles

import sympy as sp
from sympy.polys.rings import ring
from functools import lru_cache

R, *symbols = ring("u,v,X,Y,e,c,M,t,d,b,B,h2,j30,j21,j12,j03,f40,f31,f22,f13,f04", sp.QQ)
u, v, X, Y, es, cs, Ms, ts, d_free, b_free, B_free, C2_free, *high = symbols
one, zero = R.one, R.zero


def inv(var):
    i = R.gens.index(var)
    m = [0] * R.ngens
    m[i] = -1
    return R.from_dict({tuple(m): sp.QQ.one})


def run(c, M, t):
    e, ie, ic, iM = one, one, inv(cs) if c == cs else one/c.LC, inv(Ms) if M == Ms else one/M.LC
    def lift(expr):
        values = {"c": (c,ic), "M": (M,iM), "t": (t,None), "d": (d_free,None)}
        result = zero
        for term in sp.expand(expr).as_ordered_terms():
            rational, powers = term.as_coeff_Mul()
            item = one*sp.QQ.convert(rational)
            for variable, power in powers.as_powers_dict().items():
                if variable == 1:
                    continue
                a, ia = values[str(variable)]
                item *= (a if power > 0 else ia)**abs(int(power))
            result += item
        return result
    iu = inv(u)

    @lru_cache(None)
    def vp(n):
        return (M * u - u * u - c * c) ** (n // 2) * v ** (n % 2)

    def red(poly, order=5):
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

    def product(f,g):
        fp = [hom(f,k) for k in range(5)]
        gp = [hom(g,k) for k in range(5)]
        return red(sum((vi*vj for i,vi in enumerate(fp) if vi for vj in gp[:5-i] if vj),zero),4)

    def dot(a,b):
        return red(product(a[0],b[0])+(M-u)*ic**2*product(a[1],b[1])
                   -v*ic*(product(a[1],b[2])+product(a[2],b[1]))+u*product(a[2],b[2]),4)

    p,A,C,a,nn = map(lift,profiles())
    lam = 2*t
    K = M*p*ic+M*t*ic**2+2*t**2*ic+6*t
    c1 = -(K+lam)/2
    P = p*X**2+c**2*(p-2)*Y**2
    psi = -(X**2*ic+c*Y**2)/2
    DD = c**2*(B_free-3*b_free)
    m2 = a * X**2 + b_free * X * Y + d_free * Y**2
    f3 = A * X**3 + B_free * X**2 * Y + C * X * Y**2 + DD * Y**3
    m3 = sum((var * X ** (3 - i) * Y**i for i, var in enumerate(high[:4])), zero)
    f4 = sum((var * X ** (4 - i) * Y**i for i, var in enumerate(high[4:])), zero)
    Im = 1 + X + m2 + P + c1 * psi + m3 + f3 + f4
    density_rest = -X + m2 + m3
    im = one
    taylor_term = one
    for _ in range(4):
        taylor_term = red(-taylor_term * density_rest, 4)
        im += taylor_term

    def ix(poly):
        return R.from_dict(
            {
                m[:2] + (m[2] + 1,) + m[3:]: co / sp.QQ(m[2] + 1)
                for m, co in poly.items()
            }
        )

    # An embedded point has tangent displacement T and normal label vector (U,V).
    # The body connection includes the constant torsion offset; the oriented Gram determinant is 1.
    def terms(T, U, V):
        fs = [1 + D(T)-U,
              D(U)-c*V+u*T+t*(v*ic*U-u*V),
              D(V)+ic*U+v*ic*T+t*((M-u)*ic**2*U-v*ic*V)]
        fx = [T.diff(X), U.diff(X), V.diff(X)]
        fy = [T.diff(Y), U.diff(Y), V.diff(Y)]
        jf = [j(T), j(U), j(V)]
        bt = [product(im, product(Im,i)+h) for i, h in zip(fs, jf)]
        bs, bx, by = [dot(bt, A) for A in (fs, fx, fy)]
        m = red(
            sum(
                (
                    product(fs[i],
                        product(fx[(i + 1) % 3],fy[(i + 2) % 3])
                        -product(fx[(i + 2) % 3],fy[(i + 1) % 3]))
                    for i in range(3)
                ),
                zero,
            ),
            4,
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
    assert rx == ry == zero
    V += C3 * X**3
    bs, bx, by, m = terms(T, U, V)
    assert hom(by.diff(X) - bx.diff(Y), 2) == target2
    T += red((-X * hom(bx, 3) + Y * (ix(target2) - hom(by, 3))) / 4)
    bs, bx, by, m = terms(T, U, V)
    assert hom(bx, 3) == zero and hom(by, 3) == ix(target2)
    U += red((hom(bs, 4) - C2_free * psi**2) / 2)
    bs, bx, by, m = terms(T, U, V)
    V += iy(m3 - hom(m, 3))
    bs, bx, by, m = terms(T, U, V)
    assert hom(bs, 4) == C2_free * psi**2 and hom(m, 3) == m3
    target3 = red(lam * m3 - c1 * f3 + (nn - c1**2 - 4 * C2_free) * X * psi)
    deficit = red(hom(by.diff(X) - bx.diff(Y), 3) - target3)
    C4 = red(-deficit.diff(X).diff(X).diff(Y) * ic * iu * ie / 24)
    expected = red(
        deficit
        + (4 * u * D(C4) + 8 * e * v * C4) * X**3
        + 12 * e * c * u * C4 * X**2 * Y
    )
    bs, bx, by, m = terms(T, U, V + C4 * X**4)
    actual = hom(by.diff(X) - bx.diff(Y), 3) - target3
    assert red(actual) == expected
    assert expected.diff(X).diff(X).diff(Y) == 0
    rows = {}
    for monomial, coefficient in expected.items():
        row = monomial[:4]
        rows.setdefault(row, {})[(0,) * 4 + monomial[4:]] = coefficient
    return {
        r: sp.factor(R.from_dict(poly).as_expr()) for r, poly in sorted(rows.items())
    }


def compatibility(rows):
    c, M, t = sp.symbols("c M t")
    delta = M**2-4*c**2
    F = delta*(-3*M*t**4-4*c*t**3-(M+4*c**2)*t**2+c**2) + c**4*(3*M+16*c*t)
    assert sp.cancel(rows[-2,0,3,0] - 2*t**2*F/(3*M*c**3)) == 0
    assert sp.cancel(rows[-1,0,3,0] - (M*t**2-5*c**2)*F/(6*M*c**5)) == 0
    keys = [(0,0,1,2),(0,0,3,0),(0,1,0,3),(1,0,1,2),(1,0,3,0)]
    even = [rows[key] for key in keys]
    weights = [-3/M,3*c**2/M,6/c,1,0]
    G = sp.cancel(2*M**2*c**5*sum(w*f for w,f in zip(weights,even)))
    assert G.free_symbols == {c,M,t} and sp.denom(G) == 1 and sp.degree(G,t) == 6
    pivot = sp.Matrix([even[i] for i in (0,1,2,4)]).jacobian(sp.symbols("h2 f04 f22 f40"))
    assert sp.cancel(pivot.det(method="domain-ge")+80*M/c**5) == 0
    free_even = sp.symbols("d h2 f04 f22 f40 j12 j30")
    sp.linear_eq_to_matrix(even, free_even)
    odd = dict.fromkeys(sp.symbols("B b f13 f31 j03 j21"),0)
    others = rows.keys() - set(keys) - {(-2,0,3,0),(-1,0,3,0)}
    assert len(others) == 4 and all(rows[key].subs(odd) == 0 for key in others)
    return F,G


def normalized(expr):
    c,M,t,x,h,y = sp.symbols("c M t x h y")
    n = sp.cancel(expr.subs(t,y*c/M)).as_numer_denom()[0]
    parts = sp.Poly(n,c).terms()
    assert all(k % 2 == 0 for (k,),coef in parts)
    n = sum(coef*(x*M)**(k//2) for (k,),coef in parts)
    n,q = sp.factor(n.subs(M,4*x/(1-h))).as_numer_denom()
    assert not sp.rem(q,(h-1)**sp.degree(q,h),h)
    _, [(small,_),(big,e)] = sp.factor_list(n)
    assert small == x and e == 1
    return big


def shape_resultant(F,G):
    h,x,y = sp.symbols("h x y")
    A,B = map(normalized,(F,G))
    const,factors = sp.factor_list(sp.resultant(A,B,y))
    other = dict(factors)
    assert other.pop(h-1)==12 and other.pop(h)==2 and other.pop(x)==4
    (R,e), = other.items()
    assert e == 1 and const == -9437184
    assert sp.factor(sp.LC(sp.Poly(R,x))) == 679477248*h*(h-1)**3*(h+3)**3
    assert sp.factor(R.subs(x,0)) == 324*h**8*(h-2)*(h-1)**2*(3*h-11)**2
    return A,B,R


def verify_chambers(R):
    h,x=sp.symbols("h x")
    events = []
    for f,mult in sp.factor_list(sp.discriminant(R,x))[1]:
        for bounds,_ in sp.Poly(f,h).intervals(eps=sp.Rational(1,10**7)):
            if 0 < bounds[0] and bounds[1] < 1:
                events.append(bounds)
    events.sort()
    samples = [sp.Rational(a,b) for a,b in
               [(1,500),(1,250),(1,100),(1,8),(1,3),(1,2),(99,100),(998,1000),(9999,10000)]]
    counts=[]
    for i,(lower,upper) in enumerate(zip([(0,0)]+events,events+[(1,1)])):
        assert lower[1] < samples[i] < upper[0]
        counts.append(sp.Poly(R.subs(h,samples[i]),x).count_roots(0,sp.oo))
    assert counts == [4,4,2,0,2,2,2,4,6]
    assert events[2][1] < sp.Rational(1,20) < sp.Rational(19,100) < events[3][0]
    print("aspect critical isolations",events)
    print("positive scale counts between critical aspects",counts)
    print("uniform exclusion interval 1/20 <= h <= 19/100")


if __name__ == "__main__":
    F,G = compatibility(run(cs,Ms,ts))
    print("third and fourth metric reinsertion and all rows: PASS")
    print("even pivot -80 M/c^5; odd equations homogeneous")
    print("F =",F)
    print("G =",G)
    A,B,R = shape_resultant(F,G)
    h,x,y = sp.symbols("h x y")
    print("shape resultant degree in x:",sp.degree(R,x))
    verify_chambers(R)
    specialized = sp.Poly(R.subs(h,sp.Rational(1,2)),x).clear_denoms()[1].primitive()[1]
    assert specialized.gcd(specialized.diff()).degree() == 0
    intervals = [(sp.Rational(3,100),sp.Rational(31,1000)),(sp.Rational(52,100),sp.Rational(53,100))]
    assert all(specialized.count_roots(a,b) == 1 for a,b in intervals)
    print("h=1/2 positive scale defining polynomial:",specialized.as_expr())
    print("isolating intervals:",intervals)
    sb = sp.subresultants(A.subs(h,sp.Rational(1,2)),B.subs(h,sp.Rational(1,2)),y)[-2]
    linear = sp.Poly(sb,y)
    assert linear.degree()==1 and sp.gcd(sp.Poly(linear.LC(),x),specialized).degree()==0
    print("common scaled twist y is -constant/leading of the first subresultant")
    print("PASS")
