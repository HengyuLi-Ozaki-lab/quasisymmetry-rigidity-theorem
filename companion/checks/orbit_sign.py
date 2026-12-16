"""Appendix J. The numerator of X-W singles out the linear factor.

Use the two local inputs and the position row. After forming its remainder,
all sign checks use integer arithmetic on at most a five by five determinant.
The comparison via signed remainders in orbit_rates.py is not used here.
"""
import math
from itertools import permutations
from orbit_rates import sp,exterior,local,T,J,K,C,x,Q
if not __debug__:raise RuntimeError("enable assertions")
t,y,s=sp.symbols('t y s')

def prim(f):
    return sp.Poly(f,y,t,domain=sp.QQ).clear_denoms(convert=True)[1].primitive()[1]

def syl(f,g,z):
    """Sylvester determinant by permutations, with no division or root selection."""
    w=t if z==y else y
    m,n=[sp.degree(v,z) for v in (f,g)]
    rows=[]
    for v,size in ((f,n),(g,m)):
        a=sp.Poly(v,z).all_coeffs()
        for i in range(size):rows.append([0]*i+a+[0]*(size-i-1))
    d=sp.Poly(0,w)
    for perm in permutations(range(m+n)):
        terms=[rows[j][k] for j,k in enumerate(perm)]
        if 0 in terms:continue
        sign=(-1)**sum(k>l for j,k in enumerate(perm)for l in perm[j+1:])
        d+=sign*math.prod(sp.Poly(e,w)for e in terms)
    return d.as_expr()

def split(f,k):
    """Evaluate the two cleared expressions from the coefficients of f."""
    p=sp.Poly(f,s,domain=sp.ZZ)
    assert p.degree()==10
    b=[p.nth(j)*k**(10-j)for j in range(11)]
    left=[sum(b[i]*math.comb(10-i,j-i)for i in range(j+1))for j in range(11)]
    right=[sum(b[i]*math.comb(i,j)for i in range(j,11))for j in range(11)]
    return min(left+right)>0

def check(row,n):
    P=sp.Poly(row.xreplace(local(n)),x)
    assert P.degree()==2
    c,b,a=P.all_coeffs()
    p,q=sp.expand(a+2*T*J*c),sp.expand(b-2*T*c)
    assert not p.has(C) and not q.has(C)
    marked=n*T/(1-n)
    y0=1+n*(2-n)*T/(1-n)**2
    assert sp.cancel(marked**2+2*T*(marked-(y0-1)/2))==0
    assert sp.cancel(n*(marked+T)-marked)==0
    tau=1+t if n==Q(2,3) else -t
    sub={T:tau,J:(y-1)/2}
    line=y0.subs(T,tau)
    numerator=(p+marked*q).subs(sub)
    assert not sp.expand(numerator.subs(y,line))
    ratio=sp.cancel(numerator/(y-line))
    assert not sp.denom(ratio).has(y,t)
    F,B=prim(ratio),prim(q.subs(sub))
    if F.nth(2,3)<0:F=-F
    assert F.degree_list()==B.degree_list()==(2,3)
    F,B=F.as_expr(),B.as_expr()
    edge=B.subs(y,line)
    if n==Q(2,3):
        assert line==9+8*t
        assert min(sp.Poly(edge,t).all_coeffs())>0
        shifted=sp.Poly(F.subs(y,y+1),y,t)
        assert all(c>0 for c in shifted.coeffs()) and shifted.nth(0,0)>0
        A=sp.expand(F-2*B)
        assert sp.degree(A,t)==2
        f=-syl(F,A,t)
        R=sp.cancel((1+s)**10*f.subs(y,1/(1+s)))
        dim=5
    else:
        assert line==1-175*t/81
        expr=sp.cancel((1+s)**5*edge.subs(t,81*s/(175*(1+s))))
        terms=sp.Poly(expr,s).all_coeffs()
        assert len(terms)==6 and min(terms)>0
        R=syl(F,B,y).subs(t,s)
        dim=4
    k=next(k for k in range(1,20)if split(R,k))
    assert k==(17 if n==Q(2,3)else 1)
    print('PASS marked point, exact linear factor and its exclusion, bidegrees (2,3)')
    print('PASS Sylvester size',dim,'degree 10, first split',k,'all 22 coefficients strictly positive')

    return prim(p.subs(sub)).as_expr(), B, F, sp.expand(R), k

if __name__=='__main__':
    ex=exterior()
    for n in (Q(2,3),Q(7,16)):check(ex,n)
