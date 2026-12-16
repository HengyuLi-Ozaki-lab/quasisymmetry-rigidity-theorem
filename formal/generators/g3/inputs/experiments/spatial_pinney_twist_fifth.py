"""Fifth-order negative Laurent modes on the constant torsion-offset branch."""

from spatial_pinney_twist import profiles
import spatial_pinney_twist_fourth as fourth

import sympy as sp
from sympy.polys.rings import ring
from functools import lru_cache

R, *symbols = ring("u,v,X,Y,e,c,M,t,d,b,B,h2,j30,j21,j12,j03,f40,f31,f22,f13,f04,k40,k31,k22,k13,k04,g50,g41,g32,g23,g14,g05,n3", sp.QQ)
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

    def red(poly, order=6):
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
        fp = [hom(f,k) for k in range(6)]
        gp = [hom(g,k) for k in range(6)]
        return red(sum((vi*vj for i,vi in enumerate(fp) if vi for vj in gp[:6-i] if vj),zero),5)

    def dot(a,b):
        return red(product(a[0],b[0])+(M-u)*ic**2*product(a[1],b[1])
                   -v*ic*(product(a[1],b[2])+product(a[2],b[1]))+u*product(a[2],b[2]),5)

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
    f4 = sum((var * X ** (4 - i) * Y**i for i, var in enumerate(high[4:9])), zero)
    m4 = sum((var*X**(4-i)*Y**i for i,var in enumerate(high[9:14])),zero)
    f5 = sum((var*X**(5-i)*Y**i for i,var in enumerate(high[14:20])),zero)
    n3 = high[20]
    Im = 1 + X + m2 + P + c1 * psi + m3 + f3 + m4 + f4 + f5
    density_rest = -X + m2 + m3 + m4
    im = one
    taylor_term = one
    for _ in range(5):
        taylor_term = red(-taylor_term * density_rest, 5)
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
            5,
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
    V += C4 * X**4
    # The correction below is exact on every fourth-compatible jet.
    # Away from the fourth-order compatibility variety it is a polynomial extension.
    T += red((-X*hom(bx,4)+Y*(ix(target3)-hom(by,4)))/5)
    bs,bx,by,m = terms(T,U,V)
    U += hom(bs,5)/2
    bs,bx,by,m = terms(T,U,V)
    V += iy(m4-hom(m,4))
    bs,bx,by,m = terms(T,U,V)
    assert hom(bs,5)==0 and hom(m,4)==m4
    target4 = red(lam*m4-c1*f4-(nn-c1**2)*m2*psi-2*C2_free*P*psi-n3*psi**2)
    deficit = red(hom(by.diff(X)-bx.diff(Y),4)-target4)
    C5 = red(-deficit.diff(X).diff(X).diff(X).diff(Y)*iu*ic/120)
    expected = red(deficit + (5*u*D(C5)+10*v*C5)*X**4 + 20*c*u*C5*X**3*Y)
    fs,fx,fy,fm = terms(T,U,V + C5*X**5)
    actual = red(hom(fy.diff(X)-fx.diff(Y),4)-target4)
    assert expected==actual
    assert actual.diff(X).diff(X).diff(X).diff(Y)==0
    rows = {}
    for monomial, coefficient in actual.items():
        row = monomial[:4]

        rows.setdefault(row,{})[(0,)*4+monomial[4:]]=coefficient
    return {r: sp.factor(R.from_dict(poly).as_expr()) for r,poly in sorted(rows.items())}


def fifth_elimination():
    M,c,t,h,x,y = sp.symbols("M c t h x y")
    fourth_rows = fourth.run(fourth.cs,fourth.Ms,fourth.ts)
    F,G = fourth.compatibility(fourth_rows)
    A,B,R = fourth.shape_resultant(F,G)
    fifth_rows = run(cs,Ms,ts)
    keys = [(0,0,1,2),(0,0,3,0),(0,1,0,3)]
    weights = [2*t**2/M,-2*c**2*t**2/M,-3*t**2/c]
    residue = fifth_rows[-2,0,4,0] - sum(w*fourth_rows[k] for w,k in zip(weights,keys))
    H = sp.cancel(30*M**2*c**7*residue)
    assert sp.denom(H)==1 and H.free_symbols == {c,M,t}
    C = fourth.normalized(H)
    const,factors = sp.factor_list(sp.resultant(A,C,y))
    other = dict(factors)
    assert other.pop(h-1)==20 and other.pop(h)==2 and other.pop(x)==6 and other.pop(h+3*x)==2
    (S,e),=other.items()
    assert e==1 and sp.degree(S,x)==11 and sp.degree(S,h)==13
    assert sp.gcd(R.subs(h,sp.Rational(1,2)),S.subs(h,sp.Rational(1,2)))==1
    print("h=1/2: both genuine fourth-order scales fail fifth order")
    middle = [(0,0,0,4),(0,0,2,2),(0,0,4,0),(0,1,1,3),(1,0,0,4),(1,0,2,2),(1,0,4,0)]
    midweights = [1/M,-c**2/(2*M),0,c/4,1,0,0]
    linear = sp.cancel(sum(w*fifth_rows[k] for w,k in zip(midweights,middle)))
    fourth_keys = [*keys,(1,0,3,0)]
    independent = [fourth_rows[k] for k in fourth_keys]
    pivots = sp.symbols("h2 f04 f22 f40")
    matrix = sp.Matrix(independent).jacobian(pivots)
    fourth_weights = sp.Matrix([linear]).jacobian(pivots)*matrix.inv()
    scalar = sp.cancel(linear-sum(w*f for w,f in zip(fourth_weights,independent)))
    assert scalar.free_symbols == {M,c,t}
    numerator,denom = sp.fraction(scalar)
    assert sp.Poly(denom,c,M).is_monomial
    E = fourth.normalized(numerator)
    print("fifth-order middle-row contraction eliminates all profile parameters")
    return A,B,C,R,S,E


def certify_integer_resultants(A,E,R,S):
    h,x,y = sp.symbols("h x y")
    _,factors = sp.factor_list(sp.resultant(A,E,y))
    factors = dict(factors)
    assert factors.pop(h-1)==16 and factors.pop(h)==2 and factors.pop(x)==4
    (T,multiplicity), = factors.items()
    assert multiplicity == 1 and sp.degree(T,x)==16 and sp.degree(T,h)==20
    aspect_factors = sp.factor_list(sp.resultant(R,S,x))[1]
    nonlinear=[]
    for factor,power in aspect_factors:
        poly=sp.Poly(factor,h)
        if poly.degree()==1:
            root=-poly.TC()/poly.LC()
            assert not 0<root<1
            print("excluded linear aspect root",root)
        else:
            nonlinear.append(factor)
    assert sorted(sp.degree(f,h) for f in nonlinear)==[20,138]
    assert sp.gcd(sp.prod(nonlinear),sp.resultant(R,T,x))==1
    print("integer eliminations: gcd of degree-20 times degree-138 factor with Res_x(R,T) = 1")
    return aspect_factors


if __name__ == "__main__":
    from spatial_pinney_twist_intervals import exclude_boxes
    A,B,C,R,S,E = fifth_elimination()
    aspect_factors = certify_integer_resultants(A,E,R,S)
    exclude_boxes(A,B,C,R,S,E,aspect_factors)
