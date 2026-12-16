"""Eliminate the remaining invariant profiles and test four scalar equations.
Only coefficient extraction, fixed-size determinants and Euclidean division.
"""
from pinney import sp,higher,g,c,M,t,ic,iM
if not __debug__:raise RuntimeError('Run without -O')
h,x,y=sp.symbols('h x y')

def shapes(P,Q):
    # A fourth-order relation that is valid also at t=0.
    delta=M*M-4*c*c
    F=delta*(-3*M*t**4-4*c*t**3-(M+4*c**2)*t**2+c*c)+c**4*(3*M+16*c*t)
    assert P[-2,0,0]==2*t*t*F*iM*ic**3/3
    assert P[-1,0,0]==(M*t*t-5*c*c)*F*iM*ic**5/6
    r=[P[j] for j in ((0,0,2),(0,0,0),(0,1,3),(1,0,0))]
    def subtract(f0,w):return f0-sum((b0*p0 for b0,p0 in zip(w,r)),0)
    G=2*M*M*c**5*subtract(P[1,0,2],[3*iM,-3*c*c*iM,-6*ic])
    C=30*M*M*c**7*subtract(Q[-2,0,0],[2*t*t*iM,-2*c*c*t*t*iM,-3*t*t*ic])
    J=iM*Q[0,0,4]-c*c*iM*Q[0,0,2]/2+c*Q[0,1,3]/4+Q[1,0,4]
    # An explicit combination. All denominators are nonzero from the conic.
    w0=(-45*M*M*t*t-126*M*M-155*M*c*c-240*M*c*t+180*c*c*t*t-52*c*c)*iM**2/40
    w1=-c*c*(w0+c*c*iM/2)
    w2=(15*M*M*t*t+140*M*M+215*M*c*c+360*M*c*t-220*c*c*t*t+152*c*c)*iM*ic/40
    w3=-21*c**4*iM/10
    w=[w0,w1,w2,w3]
    minor=[g[i] for i in (17,26,24,22)]
    mat0=[[z.diff(v0) for v0 in minor] for z in r]
    assert mat0==[[(M-4*c*c)*ic/2,6*M*ic**3,-4*M*ic,0],
        [-(M+4*c*c)*ic**3/2,0,-M*ic**3,4*M*ic],
        [g[0].ring.one/3,4*ic**2,-8*g[0].ring.one/3,0],
        [-ic**3,0,3*ic**3,-2*ic]]
    matrix=sp.Matrix([[f.as_expr() for f in row] for row in mat0])
    assert sp.cancel(matrix.det(method='domain-ge')+80*sp.Symbol('M')/sp.Symbol('c')**5)==0
    assert all(not subtract(J,w).diff(z) for z in minor)
    E=240*M**3*c**5*subtract(J,w)
    scalars=[F,G,C,E]
    for q0 in scalars:
        assert all(all(not de or j in (2,3,4) for j,de in enumerate(mon)) for mon in q0)
        assert all(min(mon)>=0 for mon in q0)
    print('PASS all profile columns cancel. Scalar term counts',list(map(len,scalars)))
    return list(map(normalize,scalars))

def primitive(f,*symbols):
    z=sp.Poly(f,*symbols,domain=sp.QQ).clear_denoms(convert=True)[1].primitive()[1]
    return z.as_expr() if z.LC()>0 else -z.as_expr()

def normalize(f):
    # t=yc/M, c^2=xM, M=4x/(1-h). Remove a monomial in x and 1-h.
    terms=[]
    for ex,co in f.items():
        ic0,im0,it0=ex[2:5]
        assert (ic0+it0)%2==0
        j=(ic0+it0)//2
        k=im0-it0+j
        terms.append((sp.Rational(co)*sp.Rational(4)**k,k+j,it0,-k))
    u0=min(t[1] for t in terms)
    w0=min(t[3] for t in terms)
    out=primitive(sum(co*x**(i-u0)*y**j*(1-h)**(k-w0) for co,i,j,k in terms),h,x,y)
    assert all(sp.expand(out.subs(z,f0))!=0 for z,f0 in ((x,0),(h,1)))
    return out

def divide_exact(f,q,*symbols):
    return sp.Poly(f,*symbols,domain=sp.QQ).exquo(sp.Poly(q,*symbols,domain=sp.QQ)).as_expr()

def projections(quad):
    A,B,C,E=quad
    for name,f in zip("ABCE",quad):
        print(name,'degrees',tuple(sp.degree(f,q) for q in (h,x,y)),'terms',len(sp.Poly(f,h,x,y).terms()))
    assert [tuple(sp.degree(f,q) for q in (h,x,y)) for f in quad]==[(3,2,4),(5,3,6),(7,3,8),(7,4,8)]
    assert [len(sp.Poly(f,h,x,y).terms()) for f in quad]==[14,34,89,100]
    assert A==sp.expand(h*(1-h)**2*(3*y**4+4*y**3)+4*h*(1-h)*y**2+16*h*x*((1-h)*y**2-1)-16*x**2*(4*(1-h)*y+3))
    R=primitive(divide_exact(sp.resultant(A,B,y),h**2*(h-1)**12*x**4,h,x),h,x)
    S=primitive(divide_exact(sp.resultant(A,C,y),h**2*(h-1)**20*x**6*(h+3*x)**2,h,x),h,x)
    assert [(sp.degree(z,h),sp.degree(z,x)) for z in (R,S)]==[(13,11),(13,11)]
    H=sp.resultant(R,S,x)
    assert sp.degree(H,h)==220
    F=divide_exact(H,h**47*(h-1)**13*(h-2)**2,h)
    F=sp.Poly(F,h,domain=sp.ZZ)
    assert F.degree()==158
    print('PASS exact projections R,S degrees (13,11). Projected degree 220, remaining degree 158.')
    return R,S,F

def modular(quad,R,F):
    # A nonzero degree-158 projection controls reduction. There is no
    # need to factor it or to assume its quotient ring is a field.
    A,_,_,E=quad
    m=23
    domain=sp.GF(m).poly_ring(x,h)
    ap=sp.Poly(A,y,domain=domain)
    ep=sp.Poly(E,y,domain=domain)
    assert (ap.degree(),ep.degree())==(4,8)
    J=ap.resultant(ep).as_expr()
    assert sp.degree(J,x)==20
    P=F.set_modulus(m)
    assert P.degree()==158
    print('modulus 23, leading and constant terms of the projection',P.LC(),P.TC())
    def to_list(q):
        g=sp.Poly(q,x,domain=sp.GF(m).poly_ring(h))
        return [sp.Poly(g.nth(j),h,modulus=m).rem(P) for j in range(g.degree()+1)]
    def trim(t):
        while t and not t[-1]:t.pop()
        return t
    def normalize(q):
        # Each inverse step also checks Bezout over F_23[h].
        inv,coef,gcd=q[-1].gcdex(P)
        assert gcd.is_one and q[-1]*inv+P*coef==gcd
        return [(u*inv).rem(P) for u in q]
    def divide(left,right):
        assert right[-1].is_one
        r=list(left)
        while len(r)>=len(right):
            lead=r.pop()
            delay=len(r)-len(right)+1
            for j,t in enumerate(right[:-1]):
                r[j+delay]=(r[j+delay]-lead*t).rem(P)
            trim(r)
        return r
    num,den=to_list(J),to_list(R)
    assert len(num)==21 and len(den)==12
    deg=[20]
    pivots=[]
    while den:
        deg.append(len(den)-1)
        pivots.append(int(den[-1].eval(0))%m)
        unit=normalize(den)
        if len(unit)==1:
            assert unit[0].is_one
            break
        num,den=unit,divide(num,unit)
    assert deg==[20]+list(range(11,-1,-1))
    assert pivots==[0,15,21,7,0,14,16,8,4,16,22,12]
    assert int(P.LC())==8 and int(P.TC())==6
    print('x degrees',deg)
    print('constant coefficients in h of pivots before normalization',pivots)
    print('PASS all required leading coefficients are units mod (23,F), no common root in characteristic zero')
def verify():
    quad=shapes(*higher())
    R,S,F=projections(quad)
    modular(quad,R,F)
    return quad,R,S,F
if __name__=='__main__':verify()
