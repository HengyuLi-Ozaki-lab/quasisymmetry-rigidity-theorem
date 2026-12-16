"""Unit speed at a null position. Derive both clocks from the same three rows.

Local letters in the code: h = sigma D Z+/Z+, p = h+1, B = g+t+h.
The two speed charts are related before reduction. After reduction the
weighted four-variable computation is checked separately by null_rank.py.
"""
from functools import lru_cache
from itertools import permutations
import sympy as sp
import null_chart as base
import null_limits as src
import null_rank as rank
if not __debug__:raise RuntimeError("enable assertions")
R=src.R
g,t,E,v,h,f,l,A,d,w,a,b,L,K,p0,p1,p2,*extra=R.gens
j=extra[-1]
zero,one,I=R.zero,R.one,R.from_expr(sp.I)
def face(q):return q.compose({A:zero,j:zero})

def shift(q,n,solved=True):
    """Multiply the weight-n expression by h^n and substitute E=1/h.
    Before elimination the old second jet h_- goes to slot E."""
    ans={}
    for m,c in q.items():
        r=n-m[0]-m[1]-m[2]-2*m[3]-2*m[4]-3*m[5]-3*m[6]
        assert r>=0
        assert not solved or not any(m[4:7])
        e=(*m[:2],m[4],m[3],r,*m[5:])
        ans[e]=ans.get(e,0)+c
    return R.from_dict(ans)

def make(rows,data):
    P,H,N=[shift(src.convert(q,True),n,False)for q,n in zip(rows,(2,3,4))]
    assert P.degree(g)==H.degree(g)==1
    assert face(P.diff(g))==h
    assert face(H.diff(g))==v-5*h-2-I*10*h*d*(a*b+w*w)/3
    C=1+j+4*A*a*d*w
    dh=v-2*h*h
    vel={g:g*(C-h-t),A:-A*C,d:d*(C-h),h:dh,j:j*(t-h),
         w:a*A*(2*d*(a*a*A*A-a*b-w*w)-I*(1-j)),
         t:E-(h+t)*t,v:f-3*h*v,E:l-(2*h+t)*E}
    DP=base.deriv(P,vel)
    assert P.diff(E)==DP.diff(f)==DP.diff(l)==H.diff(f)==one and H.diff(l)==-one
    pivot=E-P
    sub={E:pivot,f:f-((DP+H)/2).compose(E,pivot),l:l-((DP-H)/2).compose(E,pivot)}
    assert all(not z.compose(sub) for z in (P,DP,H))
    def reduce_product(y):
        r={}
        for m,c in y.items():
            u=min(m[0],m[-1])
            e=list(m)
            e[0]-=u;e[-1]-=u;e[7]+=u;e[8]+=2*u;e[10]+=2*u
            e=tuple(e)
            r[e]=r.get(e,0)+c
        return R.from_dict(r)
    vel={k:z.compose(sub)for k,z in vel.items() if k!=E}
    for k in (t,v):vel[k]=reduce_product(vel[k])
    Y=reduce_product(N.compose(sub))
    F,D=src.derive(rows,data)
    assert Y==shift(F,4)
    assert h*vel[t]==shift(D[t],3)+dh*t
    assert h*vel[v]==shift(D[v],4)+2*dh*v
    print('PASS direct change of clock, two integrality pivots and scalar observation',len(Y))
    return Y,vel

def principal(Y,vel):
    # After transformation these four slots now mean g,B,p,V.
    low={k:face(vel[k])for k in (g,t,h,v)}
    def change(z):
        return z.compose({t:t-g-h,v:v+h*h-h}).compose({h:h-one})
    def read(q):
        return sum((g**x*t**y*h**z*v**w*c for (x,y,z,w),c in q.items()),zero)
    for p,m in zip([g,g+t+h,h+1,v-h*h+h],rank.vel):
        assert change(base.deriv(p,low))==read(m)
    assert change(face(Y))==read(rank.obs)
    assert read(rank.obs)==h*(h-3)*(g+h)+t*(h*(t-g-2*h)+9*(h-1))+v*(
        -g*g-g*h+3*g+5*h+3+3*g*t-2*t*t-2*t)-2*v*v
    print('PASS principal equations and every integer coefficient of the unit rank input')

def det(M):
    n=len(M)
    def sign(q):return (-1)**sum(1 for i,k in enumerate(q)for z in q[:i] if z>k)
    return sum((sign(q)*sp.prod(M[i][u] for i,u in enumerate(q))for q in permutations(range(n))),zero)
def cut(q,n,ids):
    return R.from_dict({m:c for m,c in q.items() if sum(m[k] for k in ids)<=n})

def local(Y,vel,idx,n):
    """Taylor coefficients transverse to one of the three curves.
    On I the parameter is g, on II and III the h slot now denotes p."""
    if idx==1:
        keys=[h,v,t];x=g;center={h:-one,v:2*one,t:1-g};G=g
    elif idx==2:
        keys=[g,v,t];x=h;center={g:-h,t:one,v:(h-1)*(h-2)};G=-h
    else:
        assert idx==3
        keys=[g,v,t];x=h;center={g:-2*h,t:h+1,v:2-3*h};G=-2*h
    sc=[R.gens.index(k) for k in keys+[A]]
    sh={k:k+u for k,u in center.items()}
    inv=base.power(G,-1)
    if idx!=1:inv*=sum(((-g*base.power(G,-1))**k for k in range(n)),zero)
    def st(q):
        q=cut(q,n,[7,R.ngens-1])
        if idx!=1:q=q.compose({h:h-one})
        q=cut(q.compose(sh),n,sc+[R.ngens-1])
        return cut(q.compose({j:a*a*d*d*A*inv}),n,sc)
    rates={s:st(vel[s]) for s in [*keys,A,w,d,x]}
    for k in keys:
        rates[k]-=center[k].diff(x)*rates[x]
        assert not cut(rates[k],0,sc)
    z=st(Y)
    assert not cut(z,0,sc)
    return keys,x,sc,z,rates

def tangent(Y,vel):
    for i in (3,2,1):
        keys,x,sc,y,rates=local(Y,vel,i,1)
        M=[]
        for n in range(4):
            M.append([y.diff(k)for k in keys+[A]])
            y=cut(base.deriv(y,rates),1,sc)
        if i==3:
            assert det(M)==-96*a*a*d*d*h**11*(28*h**3+157*h**2-286*h+83)
            assert 28+2*157-4*286+8*83
            print("PASS III, fourth determinant, moving point and p=1/2")
        else:
            m=[r[:3]for r in M[:2]]+[[one,zero,one]]
            assert det(m)==(3*g**3*(2*g-1) if i==1 else h**3*(h+3))
            assert not det([r[:3]for r in M[:3]]) and not det(M)
            print('PASS rank two and augmented minor on curve',i)

if __name__=='__main__':
    rows=base.position()
    Y,vel=make(rows,base.chart(rows))
    principal(Y,vel)
    tangent(Y,vel)
