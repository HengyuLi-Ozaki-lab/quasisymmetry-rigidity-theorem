"""Null coordinates at fast speed derived from the three position equations.
The computations use independent jets before differential closure. No table input.
"""
from functools import lru_cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring
from poleforms import prepare
if not __debug__:raise RuntimeError('enable assertions')
R,g,t,r,v,h,f,l,A,d,w,a,b,L,K,p0,p1,p2,*extra=ring('g t r v h f l A d w a b L K p0 p1 p2 m0 m1 m2 f0 f1 f2 f3 n',sp.QQ_I)
one,zero,I=R.one,R.zero,R.from_expr(sp.I)
def power(m,n):
    if n>=0:return m**n
    (k,c),=m.items()
    return m.ring.from_dict({tuple(i*n for i in k):c**n})

T=A*d
Z=power(T,-1)
J=a*a*r*g*d
E=r*g**2
rho=2*a*T*E
left=[(s*Z+y*J)/2 for s,y in zip([one,one,g*v,g*f],[one,g*t,g*h,g*l])]
right=[-I*(s*Z-y*J)/2 for s,y in zip([one,one,g*v,g*f],[one,g*t,g*h,g*l])]
def conv(q,s,n):return sum((comb(n,j)*q[j]*s[n-j] for j in range(n+1)),zero)
def position():
    """Jets of orders zero through four, multiplied by rho^j before substitution."""
    k=[one]
    W=[w]
    B=[A]
    X=[]
    for n in range(4):
        X.append(W[n]+left[n]*power(2*a,-1))
        k.append(rho*conv(k,X,n))
        B.append(-2*rho*conv(B,X,n))
        W.append(rho*(conv(B,right,n)+a**2*conv(B,B,n)-(a*b if n==0 else zero)-conv(W,W,n)))
    j=[one,w*power(a,-1),a,b,L,K,p0,p1,p2,*extra,*k[1:],zero,zero,*[s*power(a,-1) for s in W[1:]],zero,zero]
    @lru_cache(None)
    def slot(i,n):
        assert j[i]
        return power(j[i],n)
    def row(q,n,scale):
        result=zero
        for m,c in q.items():
            curvature=m[0]+sum(m[17:23])
            assert curvature%2==0
            weight=sum((i%6+1)*e for i,e in enumerate(m[17:]))
            mon=scale*c*power(A,-curvature//2)*power(rho,n-weight)*power(Z*J*g,-1)
            for i,e in enumerate(m[1:],1):
                if e:mon*=slot(i,e)
            result+=mon
        assert all(min(e[:10]+e[11:])>=0 for e in result)
        print('order',n,'terms before and after substitution',len(q),len(result))
        return result
    rows=[row(q,n,scale) for q,n,scale in zip(prepare(isotropic=True),(2,3,4),(one,-I,one))]
    assert [len(p) for p in rows]==[54,341,1306]
    return rows

def deriv(p,D):
    return sum((p.diff(k)*s for k,s in D.items()),p.ring.zero)
def chart(rows):
    """Cancel the second and third jets and give the scalar observation."""
    p,m,n=rows
    C=1+T*(J+4*a*w)
    D={g:g*(1-g*(v+t)+E*C),t:h-E*t*C,r:r*(g*(v+2*t)-2*E*C),
       v:f+g*v*(t-v)-E*C*v,h:l+(1-g*v-E*C)*h,
       A:-A*E*C,d:d*(E*C-1),w:rho*(A*right[0]+a*a*A*A-a*b-w*w)}
    assert not p.diff(f) and not p.diff(l)
    dp=deriv(p,D)
    print("pivots",*[str(y)[:120] for y in (p.diff(h),dp.diff(f),dp.diff(l),m.diff(f),m.diff(l))])
    assert p.diff(h)==one and dp.diff(f)==one and dp.diff(l)==one and m.diff(f)==one and m.diff(l)==-one
    H=h-p
    F=f-(dp+m)/2
    B=l-(dp-m)/2
    assert not H.diff(h)
    sub={h:H,f:F.compose(h,H),l:B.compose(h,H)}
    for q in [p,m,dp]:assert not q.compose(sub)
    scalar=g*n.compose(sub)
    Xc=g*(t+v+1)+E
    Zc=g*t-E
    Uc=g*v-1+E
    # Xc-(Zc+Uc)=g+1+E
    assert Xc-Zc-Uc==g+1+E
    chart=[Xc,Zc,Uc,E,A,d,w]
    data=[deriv(q,D).compose(sub) for q in chart]+[scalar]
    assert all(not p.diff(k) for p in data for k in (h,f,l))
    print('PASS three unit pivots and residual scalar. Seven speeds and observation:',*[len(q) for q in data])
    return data
if __name__=='__main__':
    data=chart(position())
