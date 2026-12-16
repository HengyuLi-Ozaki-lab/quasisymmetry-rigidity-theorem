"""Two dimensionless functions at the slow pole, from position coefficients.

This derivation uses the transverse recurrence in ordinary.py and only the
two rows of transport.csv as local input. The stored terminal polynomials
are read *after* the calculation to compare the two presentations.
"""
import csv
from fractions import Fraction
from functools import lru_cache
from math import comb
import ordinary as physical
from sympy.polys.rings import ring
import slow_rank as rank

if not __debug__:raise RuntimeError("enable assertions")
QQ=physical.sp.QQ
R,*gens=ring('X L H D M N Y J q U V u1 u2 u3 u4 u5 u6 z1 z2 z3 z4 z5 z6',QQ)
X,L,H,D,M,N,Y,J,q,U,V=gens[:11]
o,zero=R.one,R.zero
u=[o/2,*gens[11:17]]
z=[o,*gens[17:23]]
rho=(X-4+L)/2
mu=(5-3*X/2-2*L+H)/2
profiles=[L,H,1+rho,zero,rho,mu,zero,zero,(7-3*H)/6+D+3*mu,zero,D,zero,N]

def scaled(row,idx):
    """Return triples (power of s, dimensionless jet monomial, coefficient)."""
    a,b=physical.a,physical.b
    m0,m1,m2=physical.m0,physical.m1,physical.m2
    f0,f1,f2,f3=physical.f0,physical.f1,physical.f2,physical.f3
    assert row.diff(m1)+3*row.diff(f1)==0
    assert a*row.diff(f3)+b*row.diff(f1)==0
    assert b*(row.diff(m0)+2*row.diff(f0))-a*(row.diff(m2)+4*row.diff(f2))==0
    # The three polynomial identities allow m1,m2,f3 to be set to 0.
    terms=[]
    for e,r in row.items():
        if any(e[j] for j in (7,10,11,13,15)):continue
        nk=e[17:23]
        ns=(e[1],)+e[23:]
        power=e[0]+sum(nk)
        weight=sum(i*j for i,j in enumerate(nk,1))+sum(i*j for i,j in enumerate(ns,1))
        assert power%2==weight%2==0
        # Omega^2=-M. b exponents include the b^-1 in omega=Omega/b.
        bpower=-power-weight-3*e[2]+e[3]-e[4]-e[5]+3*sum(ns)-4*(e[8]+e[14])-2*e[16]
        assert bpower==(-5 if idx==1 else -1)
        mpower=e[2]-sum(ns)+e[8]+weight//2-(idx==1)+e[14]
        offset=(1 if idx==0 else 2)-power//2
        assert mpower>=0 and offset>=-1
        f=o*(r*(-1)**(weight//2))*M**mpower
        for x,j in zip(profiles,e[4:17]):
            if j:f*=x**j
        terms.append((offset,nk+ns,f))
    # Before imposing any equations on the k jets, shift z to 1+(z-1).
    # Every term at s^-1 has at least two small shear factors.
    top={}
    for offset,e,f in terms:
        if offset!=-1:continue
        for j in range(e[6]+1):
            m=e[:6]+(j,)+e[7:]
            top[m]=top.get(m,zero)+comb(e[6],j)*f
    assert min(sum(e[6:]) for e,f in top.items() if f)==2
    print('row',idx,'terms before normalization',len(row),
          'terms at s^-1',sum(a==-1 for a,e,v in terms),'order in small shear jets >= 2')
    return terms

def variations(rows):
    """Slots 1, s, eps*s^q, eps*s^(q+1) with square-zero eps."""
    def product(f,g):
        a,b,c,d=f
        e,h,i,j=g
        return a*e,a*h+b*e,a*i+c*e,a*j+b*i+c*h+d*e
    def step(f,l):
        a,b,c,d=f
        h=(a*l,b*(l-2),c*(l-2*q),d*(l-2-2*q))
        return product((o/2,zero,U,zero),h)
    k=[(o,zero,zero,zero)]
    w=[(o,z[1],V,zero)]
    for i in range(6):
        k.append(step(k[-1],1))
        w.append(step(w[-1],0))
    jets=k[1:]+w
    test=[]
    for terms in rows:
        lead=top=zero
        for shift,e,f in terms:
            if shift>0:continue
            t=k[0]
            for j,v in zip(e,jets):
                for _ in range(j):t=product(t,v)
            if shift==-1:top+=f*t[2]
            lead+=f*t[2-shift]
        assert not top
        test.append(lead)
    r,h,g=test
    assert r==2*(q-3)*U+((3-q)*X+4*q-7+(2*q**3-11*q**2+17*q-6)*z[1])*V
    assert h+q*(q-1)*r/6==-(q-2)*(q-1)**2*V/2
    assert g==(q-4)*h
    assert r.diff(U)*h.diff(V)-h.diff(U)*r.diff(V)==-(q-3)*(q-2)*(q-1)**2
    print('PASS indicial determinant -(q-3)(q-2)(q-1)^2 for arbitrary X,L and z1')

def taylor(rows):
    def prod(a,b):
        return [sum((a[j]*b[i-j] for j in range(i+1)),zero) for i in range(7)]
    def step(a,l):return prod(u,[(l-2*i)*f for i,f in enumerate(a)])
    k=[[o]+[zero]*6]
    w=[z]
    for i in range(6):
        k.append(step(k[-1],1))
        w.append(step(w[-1],0))
    jets=k[1:]+w
    @lru_cache(None)
    def jet(e):
        if not any(e):return k[0]
        i=next(i for i,j in enumerate(e) if j)
        return prod(jet(e[:i]+(e[i]-1,)+e[i+1:]),jets[i])
    mat=[]
    for terms in rows:
        coeff=[zero]*7  # s^-1 through s^5
        for shift,e,f in terms:
            if shift>5:continue
            for j,v in enumerate(jet(e)[:6-shift]):coeff[j+shift+1]+=f*v
        assert not any(coeff[:2])
        mat.append(coeff[1:])
    r,h,g=mat
    assert r[1]==2*X*z[1]-L**2+3*L-H-M-4*u[1]+z[1]**2-3*z[1]
    assert h[1]==g[1]==0
    print('PASS constant terms, R1,Q1,G1 and all coefficients to order five')
    return mat

def data(i):
    xi,l=[(QQ(52,9),QQ(-80,27)),(QQ(-7796,583),QQ(-16761040,339889))][i]
    with (rank.tables/'transport.csv').open() as handle:
        j,h0,h1,h2,h3,e0,e1,e2,e3,*g=map(int,list(csv.reader(handle))[1+i])
    assert i==j and len(g)==11
    s={X:xi*o,L:l*o,z[1]:2*Y-l}
    def solve(f,t):
        f=f.compose(s)
        c=f.diff(t)
        assert c and c.is_ground
        s[t]=t-f/c.LC
        assert not f.compose(s)
    solve(h0*(-2*H+(L-2*rho)**2+16*D)+h1*J+h2*L+h3*rho,D)
    solve(M*(e0+e1*(2*rho-L))+e2*J**2+e3*J*L,M)
    solve(sum(c*x for c,x in zip(g,[M*(H-2*mu),M*(L-2*rho)**2,M*L,M,M*rho,H*J,H*L,J**2,J*L,L**2,N])),N)
    return s

def plain(f):
    keep=[gens.index(x) for x in (H,Y,J)]
    result={}
    for m,v in f.items():
        t=tuple(m[j] for j in keep)
        assert sum(t)==sum(m)
        result[t]=Fraction(int(v.numerator),int(v.denominator))
    return rank.normalize(result)

def eliminate(mat,i):
    s=data(i)
    pivots=[]
    def pivot(f,v):
        f=f.compose(s)
        c=f.diff(v)
        assert c and c.is_ground
        s[v]=v-f/c.LC
        assert not s[v].diff(v)
        pivots.append(c.LC)
        for t in reversed(list(s)):
            if t!=v and s[t].diff(v):s[t]=s[t].compose(v,s[v])
    r,h,g=mat
    pivot(r[1],u[1])
    pivot(r[2],u[2])
    ea=(g[2]+2*h[2]).compose(s)
    eb=h[2].compose(s)
    pivot(r[3],z[3])
    pivot(h[3]+g[3],z[2])
    ec=h[3].compose(s)
    pivot(r[4],u[4])
    pivot(g[4],u[3])
    pivot(h[4],z[4])
    pivot(r[5],u[5])
    pivot(h[5],z[5])
    ed=g[5].compose(s)
    assert pivots==[-4,-2,5,[QQ(235,9),QQ(33355715,339889)][i],2,
                    [QQ(32,3),QQ(-10528,583)][i],-9,4,-24]
    assert all(not f.compose(s) for f in [*r[1:],h[4],h[5],g[4],h[3]+g[3]])
    print('label',i,'pivots',*[str(k) for k in pivots])
    print('raw residual terms',*[len(f) for f in (ea,eb,ec,ed)])
    assert [len(f) for f in (ea,eb,ec,ed)]==[8,11,55,210]
    return [plain(f) for f in (ea,eb,ec,ed)]

if __name__=='__main__':
    print('SymPy',physical.sp.__version__)
    source=[scaled(row,i) for i,row in enumerate(physical.rows())]
    variations(source)
    mat=taylor(source)
    for i in range(2):
        raw=eliminate(mat,i)
        compact,rules=rank.compress(raw)
        assert compact==rank.read(i,'compact')
        assert compact==rank.compress(rank.read(i))[0]
        print('PASS direct and tabulated rows agree after reduction')
        rank.check(i,compact,rules)
