"""Classify the fast null limit directly in the physical clock.

Reading no coefficient files, verify the residual calculation on the two
singular directions, the comparison with the pure orbit, and the unscaled
quadratic needed before dividing the three small variables by Ad.
"""
from functools import lru_cache
import null_chart as base
import null_rows as end
import sympy as sp
from sympy.polys.rings import ring
if not __debug__:raise RuntimeError('enable assertions')

R,g,t,E,v,h,f,l,A,d,w,a,b,L,K,p0,p1,p2,*extra=ring(
    'g t E v h f l A d w a b L K p0 p1 p2 m0 m1 m2 f0 f1 f2 f3 n chi',sp.QQ_I)
chi=extra[-1]
zero,one,I=R.zero,R.one,R.from_expr(sp.I)
B=t+v+g
p=v-1
M=2*B+g*t+2*t*(t+1)
lam=3+7*g/2+5*t+3*g*t/2+3*t**2

def convert(poly,physical=False):
    """Remove the g normalizations of the jets. A negative g power is
    replaced only when accompanied by the corresponding A d^2 E factor."""
    result={}
    for m,c in poly.items():
        n=m[0]+int(physical)-sum(m[1:7])-m[2]
        j=max(-n,0)
        e=[max(n,0),*m[1:],j]
        e[2]-=j;e[7]-=j;e[8]-=2*j;e[10]-=2*j
        assert min(e[:10]+e[11:])>=0
        e=tuple(e)
        result[e]=result.get(e,0)+c
    return R.from_dict(result)

def reduce_product(y):
    ans={}
    for m,c in y.items():
        j=min(m[0],m[-1])
        e=list(m)
        e[0]-=j;e[-1]-=j
        for i,n in [(2,1),(7,1),(8,2),(10,2)]:e[i]+=j*n
        k=tuple(e)
        ans[k]=ans.get(k,0)+c
    return R.from_dict(ans)

def term(y,k):
    return R.from_dict({m[:2]+(0,)+m[3:]:c for m,c in y.items() if m[2]==k})

def derive(rows,data):
    P,H,N=[convert(x,True) for x in rows]
    C=1+chi+4*A*a*d*w
    D={g:g*(1-v-t+E*C),t:h+(1-v-t)*t,v:f+(1-2*v)*v,h:l+(2-2*v-t)*h,
       E:(2-v)*E,A:-A*E*C,d:d*(E*C-1),
       w:-I*a*A*E*(1-chi)+2*a*A*d*E*(a**2*A**2-a*b-w*w),chi:chi*(t-1)}
    DP=base.deriv(P,D)
    assert term(P,0)==g+h+2*t+v and P.degree(g)==1
    assert term(H,0)==f-l+v*t-h+g*v and term(N,0)==f*t+2*h*v+l
    assert P.diff(h)==DP.diff(f)==DP.diff(l)==H.diff(f)==one and H.diff(l)==-one
    h0=h-P
    sub={h:h0,f:f-((DP+H)/2).compose(h,h0),l:l-((DP-H)/2).compose(h,h0)}
    assert all(not q.compose(sub) for q in (P,H,DP))
    D={k:z.compose(sub) for k,z in D.items() if k!=h}
    D[t]=reduce_product(D[t]);D[v]=reduce_product(D[v])
    F=reduce_product(N.compose(sub))
    assert len(F)==1558
    # Compare with the calculation in the other order, solving before rescaling.
    X,Z,U,VE,VA,Vd,Vw,Y=[convert(q) for q in data]
    assert F==Y
    assert all(not reduce_product(z0-z1) for z0,z1 in zip(
        [X,Z,U,VE,VA,Vd,Vw],[base.deriv(q,D) for q in (B+E,t-E,p+E,E,A,d,w)]))
    print('PASS exact clock and scalar by both orders of rescaling and elimination')
    return F,D

def low(F,D):
    assert term(F,0)==-p*M
    assert term(D[t],0)==-(1+t)*B+t*g
    assert term(D[v],0)==-(g+2*t+2*v)*p
    assert term(base.deriv(B,D),0)==-(1+t+2*p)*B
    assert term(base.deriv(p*M,D),0)==-(4*B-3*g)*p*M-g*p*(B+t)
    J=-2*g-t**2-2*t*v-2*t-v-1
    for y,k in zip((D[t],D[v],base.deriv(B,D),F),(1+t,-t-v-1,g-v,J)):
        assert term(y,1).compose({A:zero,chi:zero})==k
    assert term(F,1).compose({g:zero,v:one,t:-one,chi:zero})==1+8*I*A**2*a**2*d
    # Two regular-branch derivative contradictions and the corner linearization.
    r=(1-g)*base.power(g,-1)
    assert r.diff(g)*g*(1+g)+(1-g)*r-(g-1)==-2*one
    y=-11*base.power(g,-1)
    z=6-y
    assert 2*z+(g+2)*y==one
    assert y.diff(g)*g*(1+g)+z+2*y-1==16*one
    assert (J.compose({v:one,t:t-1})-1+2*g+2*t)==-t**2
    print('PASS initial system, first drift, regular tests and the corner correction')

def substitute(y,mapping,n,cut):
    """Substitution in a filtered polynomial ring, discarding high orders."""
    ids=[R.gens.index(k) for k in mapping]
    @lru_cache(None)
    def mult(e):
        z=one
        for poly,i in zip(mapping.values(),e):
            for _ in range(i):z=cut(z*poly,n)
        return z
    groups={}
    for e,c in y.items():
        key=tuple(e[k] for k in ids)
        other=tuple(0 if j in ids else m for j,m in enumerate(e))
        groups.setdefault(key,{})[other]=c
    return sum((cut(R.from_dict(table)*mult(i),n) for i,table in groups.items()),zero)

def implicit(F,D,ell,cut,n,shift=False):
    """Solve F=0 for v. The coefficient is 2 at each chosen centre."""
    def transform(q):
        if shift:
            # In this calculation t represents the displacement t_old+g/2.
            q=R.from_dict({m:c for m,c in q.items() if m[2]+m[3]+m[-1]<=n})
            q=q.compose(t,t-g/2)
        return cut(q,n)
    q=transform(F)
    V=zero
    for i in range(1,n+1):
        err=substitute(q,{v:V},i,cut)
        assert not cut(err,i-1)
        V-=err/2
    assert not substitute(q,{v:V},n,cut)
    dr={k:substitute(transform(y),{v:V},n,cut) for k,y in D.items()}
    if shift:dr[t]+=dr[g]/2
    residual=dr[v]-cut(base.deriv(V,dr),n)
    second=cut(base.deriv(residual,dr)-transform(ell)*residual,n)
    assert not term(second,0)
    return V,dr,residual,second*base.power(E,-1)

def origin(F,D):
    def cut(q,n):
        return R.from_dict({m:c for m,c in q.items() if m[0]+m[1]+2*m[2]+m[3]<=n})
    V,dr,R0,S=implicit(F,D,lam,cut,5)
    assert cut(V,1)==-g-2*t
    C=g*t*(g+2*t)/4
    assert term(R0,0)==C and not term(base.deriv(C,dr)-lam*C,0)
    assert cut(reduce_product(R0),3)==C+E*(11*g+32*t)/4
    S=cut(reduce_product(S),3)
    assert cut(S,2)==(3*E-16*g*g-33*g*t-2*t*t)/4
    Y=cut(reduce_product(base.deriv(S,dr)-2*S),3)
    assert 8*Y==3*E*(g+2*t)-64*g**3-259*g*g*t-296*g*t*t-68*t**3
    sub={g:one,E:(16+33*t+2*t*t)/3}
    assert ((4*C+E*(11*g+32*t)).compose(sub)
            ==2*(2*t+1)*(16*t*t+263*t+88)/3)
    assert (8*Y).compose(sub)==-2*(2*t+1)*(16*t*t+49*t+24)
    assert (16*t*t+49*t+24).compose(t,-32*one/107)
    print('PASS origin. Leading degrees 3,2,3 and unique slope -1/2')

def transverse(F,D):
    # Retain all A powers in the common-direction calculation.
    def cut(q,n):
        return R.from_dict({m:c for m,c in q.items() if m[1]+m[2]+m[3]+m[-1]<=n})
    V,dv,R0,S=implicit(F,D,lam,cut,2,True)
    assert not cut(S,0)
    def c(y,k):return cut(y.diff(k),0)
    assert c(R0,t)==-g**2/4
    fe,rt,rj,re=c(R0,E),c(S,t),c(S,chi),c(S,E)
    assert all(m[0] for z in (fe,rt,rj) for m in z)
    assert fe.compose(A,zero)==-g*(g*g+8*g+20)/16
    assert rt.compose(A,zero)==-g*(3*g**4+18*g**3+20*g**2-136*g+496)/64
    assert re.compose(A,zero)==-(3*g**6+42*g**5+224*g**4+560*g**3+1568*g**2-992*g-192)/256
    residual=4*fe*rt*base.power(g,-2)+re+A*a*a*d*d*rj*base.power(g,-1)
    assert residual.compose(A,zero)==-(g+2)*(11*g*g+88*g-316)/16
    assert residual.diff(g).compose({A:zero,g:-2*one})==28*one
    assert residual.diff(A).compose({A:zero,g:-2*one})==a*d*(-56*I*K+196*I*L+126*w-6*a*d)
    pure={g:-2*(1+E),t:1+2*E,v:-3*E-E**2,chi:zero,A:zero}
    assert not F.compose(pure)
    assert all(not (D[m]-pure[m].diff(E)*D[E]).compose(pure) for m in (g,t,v))
    print('PASS shared direction, constant residue -2 and exact reference orbit')
    print('PASS first variation at E=A=0. Coefficient 28 and incompatible d^2 term -6')

def bound(data):
    """Unscaled degree check before the three deviations are divided by Ad."""
    from null_rows import R,E,x,z,u,A,d,H,T,a,L,K,I,w,one,part
    from math import comb
    def weight(m):return m[8]+m[11]+m[13]+m[14]
    def cut(q,n=2):return R.from_dict({m:c for m,c in q.items() if weight(m)<=n})
    def raw(q):
        temp=R.zero
        for m,c in q.items():
            assert not any(m[4:7])
            j=m[0]-m[1]-2*m[2]-m[3]
            e=(j,*m[10:17],*m[7:10],0,0,0,0,*m[17:])
            temp+=R.from_dict({e:c})*(z+E)**m[1]*E**m[2]*(1+u-E)**m[3]
        # First return the exact E=0 term, without discarding higher powers.
        t0=part(temp,0)
        assert all(m[0]>=0 for m in t0)
        at0=t0.compose(end.g,-1+x-z-u)
        out=R.zero
        for m,c in temp.items():
            j=m[0]
            y=R.from_dict({(0,*m[1:]):c})
            for k in range(3-weight(m)):
                assert j+2>=k
                out+=y*(1,j,j*(j-1)//2)[k]*(-1-E)**(j+2-k)*(x-z-u)**k
        return at0,out
    raw0,rows=zip(*(raw(q) for q in data))
    X,Z,U,VE,VA,Vd,Vw,F=rows
    assert raw0[:3]==(-(1+2*u+z)*x,-x-(1+u+z)*z,-(1+u+x+z)*u)
    assert raw0[-1]==-u*((2+z)*x+(1+z-u)*z)
    assert all(not cut(y,0) for y in [X,Z,U,F])
    assert part(cut(F,1),1)==-z+2*u-2*a*(w+I*(3*L-K))*T
    D={x:X,z:Z,u:U,E:VE,A:VA,d:Vd,w:Vw}
    def step(q):return cut(base.deriv(q,D)+H*q)
    G=step(F)
    M=step(G)
    def det(r,s):return r.diff(x)*s.diff(z)-r.diff(z)*s.diff(x)
    assert all(not part(cut(y,1),0) for y in (F,G,M))
    f,h,y=[cut(q,1)*base.power(E,-1) for q in (F,G,M)]
    assert det(f,h)==(1-E)*(1+E)**9*(1+4*E)
    test=-det(f,h)*M+det(f,y)*G+det(y,h)*F
    assert not cut(test,1) and part(test,0)==12*u*x+4*u*z
    print('PASS unscaled determinant has no linear term at any E and starts at 4u(3x+z)')

def main(rows):
    data=base.chart(rows)
    scalar,D=derive(rows,data)
    low(scalar,D)
    origin(scalar,D)
    transverse(scalar,D)
    bound(data)
    print('PASS fast null case from position rows through the unscaled bound')

if __name__=='__main__':
    print('SymPy',sp.__version__)
    main(base.position())
