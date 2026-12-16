"""Verify the choice of three independent observables in dimension three.
Use the ordinary position recursion. Both scales, including E = 0, are
kept in a single polynomial calculation with no inverse of E.
"""
import sympy as sp
import ordinary as fr
from ordinary import k, S, a, b, lam, ia, ik, ks, ss, D
if not __debug__:raise RuntimeError("Run without -O")
def verify():
    R,Y,X=fr.rows()
    C=(4*S**2*a*k**4-2*a+3*b*k**4-k**2*lam)*ia*ik**2/2+7*ss[1]*k**2*ia/6-S*k*ks[1]*ia/3
    H=X-S*ia*D(Y)-C*D(D(R))
    r,i,q,e,u,v,w,z=sp.symbols('r i q E u v w z')
    sk,sa=sp.symbols('k a')
    args=[*sp.symbols(fr.symbols)[:17],sk,sk*r,sk*i,sk*q,None,None,u,v,w,z,None,None]
    grades=[(0,0)]*17+[(j,j-1) for j in range(1,7)]+[(j-1,max(0,j-2)) for j in range(1,7)]
    def leading(name,P,expected,counts):
        out=[]
        for m,c in P.items():
            assert all(n>=0 or j in (0,2) for j,n in enumerate(m))
            assert not any(n and arg is None for arg,n in zip(args,m))
            d,h=(sum(n*g[j] for n,g in zip(m,grades)) for j in range(2))
            assert d<=expected[0] and h<=expected[1]
            if d==expected[0]:
                out.append(sp.Rational(c)*e**(expected[1]-h)*sp.prod(x**n for x,n in zip(args,m) if n))
        print(name,'terms',len(P),'leading',len(out),'weights',expected)
        if counts is not None:assert (len(P),len(out))==counts
        return sp.Add(*out)
    out=leading('R',R,(4,2),None)*sa/8
    d=leading('DR',D(R),(5,3),None)*sa/8
    h=leading('V',H,(6,4),(1696,46))*sa*sk**2/8
    a0=i+r**2-7*e*r+5*e**2
    b0=q+3*i*r-9*e*i-16*e*r**2+41*e**2*r-20*e**3
    g=4*r**4-17*e*r**3+27*e**2*r**2+3*e**3*r-25*e**4
    assert sp.expand(out-a0)==sp.expand(d-b0)==0
    # Divide by monic polynomials in q,i. Check the result by multiplication.
    b1,rem=sp.div(h-g,b0,q)
    a1,rem=sp.div(rem,a0,i)
    assert rem==0 and not sp.expand(h-g-b1*b0-a1*a0)
    assert all(not m.as_numer_denom()[1].has(e) for m in (a1,b1))
    print('DR multiplier',sp.factor(b1))
    print('R multiplier',sp.factor(a1))
    print('reduced leading expression',sp.expand(g))
    v0=sp.expand((i+r-2*r**2).subs(i,sp.solve(a0,i)[0]).subs(e,1))
    assert sp.expand(v0+(3*r-5)*(r-1))==0
    assert g.subs({e:0,r:1})==4
    for root,value in [(1,-8),(sp.Rational(5,3),sp.Rational(580,81))]:
        assert g.subs({e:1,r:root})==value
    print('PASS E=0 gives 4. For E=1 the two allowed stationary values give -8 and 580/81.')

if __name__=='__main__':
    fr.verify()
    verify()
