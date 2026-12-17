"""Symbolic local calculation and exact cross-check in six independent row records.

The new formula is tested modulo e0**4 - a/h. No fit to the numerical
directions or division by an uncertain numerical pivot is used.
"""
from fractions import Fraction as Q
import json
from pathlib import Path
import sympy as sp
from axis_rule import inputs, leading
from witness.cylindrical import DATA, CASES, cylinder

ROOT = Path(__file__).resolve().parent


def symbolic():
    x,y,h,a,k,p,U,V,w,s = sp.symbols("x y h a k p U V w s")
    X,Y,Z = sp.symbols("X Y Z")
    # W_xxx = h-k-2p/a follows from the linear part of Grad-Shafranov.
    A = a*y+k*x*y
    B = -h*x-(h-k-2*p/a)*x*x/2-k*y*y/2
    v = X*x*x+Y*x*y+Z*y*y
    L = 1+w*w
    T = V+(a-h)*U/w
    u1 = L*U*x+w*w*V*y
    z1 = (2*L*T-w*w*V)*x-L*U*y
    f0,f1 = -U/w,-u1/w
    f2 = L*((-w*U+2*h*T)*x*x-2*(w*V+2*a*U)*x*y+(w*U-2*a*T)*y*y)/2
    g2 = L*((a*a*y*y-h*h*x*x)*U-2*a*h*T*x*y)
    u2 = g2-w*f2-v
    z2 = s*x*x-sp.integrate(u2.diff(x),y)
    u,z,f = U+u1+u2,V+z1+z2,f0+f1+f2

    def term(expr, i, j):
        return sp.expand(expr).coeff(x,i).coeff(y,j)
    def vanishes(expr, max_degree):
        for d in range(max_degree+1):
            for j in range(d+1):
                assert sp.cancel(term(expr,d-j,j)) == 0

    # The radial covector begins at degree two under the nonresonance hypothesis.
    shear = u.diff(y)+z.diff(x)
    g = A*A*u.diff(x)+A*B*shear+B*B*z.diff(y)
    vanishes(g-g2,2)
    vanishes(u+w*f-(1+x)*(g-v),2)
    vanishes(z.diff(y)+u.diff(x)+g+v,1)
    fx = (f-w*u)*(1-x+x*x)-2*A*u.diff(x)-B*shear
    fy = -w*z*(1-x+x*x)-A*shear-2*B*z.diff(y)
    vanishes(fx-f.diff(x),1)
    vanishes(fy-f.diff(y),1)
    # Solve for the remaining free coefficient s in the x term of the curl.
    curl = sp.expand(fx.diff(y)-fy.diff(x))
    cx,cy = term(curl,1,0),term(curl,0,1)
    assert sp.cancel(cx.diff(s)-2*w) == sp.cancel(cy.diff(s)-2*a) == 0
    delta = h-a
    cr = 2*(p+(2*a-h)*k+a*delta*(h*(h+a)-1))+w*w*(1+3*a*delta)
    cz = 2*k+delta*(a*h+2*w*w)
    expected = (L*(cr*U+w*cz*V)+(w*w+a*h+2*a*delta)*X
                -w*delta*Y+(w*w+a*h)*Z)
    assert sp.cancel((w*cy-a*cx)/2-expected)==0
    # Transform quadratic field coefficients to the real angular components.
    j,b,c,t,n,o = sp.symbols("j b c t n o")
    obs = expected.subs({w:sp.I*n,V:-sp.I*t,
                         X:(j+b)*h/o,Y:2*sp.I*c,Z:(j-b)*a/o})
    target = ((1-n*n)*(cr*U+n*cz*t)+
              (((3*h-a)*h*a-(h+a)*n*n)*j+delta*(3*h*a-n*n)*b)/o+2*n*delta*c)
    assert sp.cancel(obs-target.subs(w,sp.I*n)) == 0
    print("PASS symbolic compatibility, mixed curvature and torsion, and signed channels")


def exact(case, n, source):
    # Four local derivatives are independent of the fourth-order and profile slopes.
    data = list(map(Q, DATA[case].split()))
    h, a, c, q = (data[j] for j in (0,2,3,7))
    mixed = h-6*c-2*q
    rz = a*q
    cr,cz,o2,k0,kc,ks = inputs(h,a,mixed,rz,n)
    assert k0 != 0 and Q(source["e4"]) == a/h
    e = sp.Symbol("e")
    z = sp.Matrix([[sum(sp.Rational(t)*e**l for l,t in enumerate(col))
                   for col in row] for row in source["rows"]])
    def reduced(expr):
        return sp.rem(sp.Poly(expr,e,domain=sp.QQ),sp.Poly(e**4-a/h,e,domain=sp.QQ)).as_expr()
    # Take a determinant for each column. Keep the entire quotient algebra,
    # including the two cubic columns not used to generate the normal.
    r = [reduced(z[:, [6,7,i]].det()) for i in range(12)]
    assert sp.gcd(sp.Poly(r[3],e),sp.Poly(e**4-a/h,e)).degree() == 0
    o = h*e*e
    expected = [k0,kc,ks*o,0,0,0,0,(1-n*n)*cr*o,(1-n*n)*n*cz*o]
    assert all(reduced(b*k0-r[3]*v)==0 for b,v in zip(r[3:],expected,strict=True))
    angle,c2,t = leading(h,a,mixed,rz,n)
    print(case,n,"PASS exact normal row","inputs",*[str(v) for v in (h,a,mixed,rz)],
          "angle",round(angle,8),"c2",round(c2,9))


def failure():
    # Regular, nonresonant, up-down symmetric data with an invisible vertical mode.
    text = "2 0 1 49/9 0 435/28 0 -101/6 -306575/126 281531/126"
    h, _, a0, c, _, _, _, q, _, _ = map(Q, text.split())
    assert h-6*c-2*q == 3 and a0*q == -Q(101,6)
    assert inputs(h,a0,3,a0*q,2)[1] == 0
    a, variables = cylinder(text, 2)
    all_hidden = [i for i,(field,x,z) in enumerate(variables) if field != 4 and i < len(variables)-2]
    hidden = a[:, all_hidden]
    rank = hidden.to_DM().rank()
    assert hidden.row_join(a[:,-1]).to_DM().rank() == rank
    assert hidden.row_join(a[:,-2]).to_DM().rank() == rank+1
    assert variables[-2:] == [(0,0,0),(2,0,0)]
    print("PASS nonresonant zero-cost vertical direction in the formal cubic system")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    symbolic()
    records=json.loads((ROOT/"witness/algebra.json").read_text())
    for case,n in CASES:
        exact(case,n,records[f"{case}-{n}"])
    failure()
