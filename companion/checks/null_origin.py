"""The common point of the three unit-speed null curves.

Letters in the coefficient ring are reused for the centred variables:
h=p, t=B, v=V, j=chi, d=1/(ad) in manuscript notation. Terms of weight
nine or higher in the second observation cannot affect any test below.
No expansion of a measured motion is made, only of polynomial identities.
"""
import sympy as sp
import null_unit as u
from null_unit import R,g,h,t,v,j,a,b,d,w,A,L,K,I,zero,one,base,det,cut
from null_fourth import replace_A
from null_data import read
if not __debug__:raise RuntimeError('enable assertions')
power=base.power
def centre(q):
    q=replace_A(q).compose({t:t-g-h,v:v+h*h-h}).compose(h,h-one)
    return R.from_dict({(*m[:8],-m[8],m[9],m[10]-m[8],*m[11:]):c for m,c in q.items()})
def weight(m):return m[0]+m[4]+2*(m[25]+m[3]+m[1])
def small(q,n):return R.from_dict({m:c for m,c in q.items()if weight(m)<=n})
def part(q,n):return R.from_dict({m:c for m,c in q.items()if weight(m)==n})
def subB(y,z,n):
    out=zero
    for k in range(y.degree(t),-1,-1):
        c=R.from_dict({(m[0],0,*m[2:]):r for m,r in y.items()if m[1]==k})
        out=small(out*z+c,n)
    return out
def leading(y):return part(y,min(map(weight,y)))
def derivative(y,M,n):
    return sum((small(y.diff(k)*r,n)for k,r in M.items()),zero)

def edge(Y,Z,M):
    """Exact reference curve on g=0. Its slope is tangent at every point."""
    for param in [{h:zero,v:zero},{g:-h,v:zero},{g:-2*h,v:-h*h}]:
        m={t:zero,j:zero,**param}
        assert not Y.compose(m) and not Z.compose(m)
        assert not M[t].compose(m) and not M[j].compose(m)
        for var,img in param.items():
            assert not base.deriv(var-img,M).compose(m)
    print("PASS both observations and tangency on all three curves with chi=0")
    def ref(q):return q.compose({g:zero,t:zero,v:j*(1-h)})
    H=(h-j)**2+2*j
    assert ref(Y)==-H*(2*j*j+j*h+3*j-h+3)
    assert ref(Z)==-8*(j+1)*H*(2*j*j+6*j*h-2*j+h*h-8*h+9)/3
    assert not ref(M[g]) and not ref(M[t])
    assert not ref(base.deriv(v-j*(1-h),M))
    assert ref(base.deriv(H,M))==2*(1-h)*H
    print('PASS invariant conic, including the two undivided observations at g=0')

def build(Y,vel,n=8):
    Y=centre(Y)
    Z=centre(read())
    M={k:centre(base.deriv(z,vel))for k,z in zip([g,h,v,t,j,w],[g,h+1,v-h*h+h,g+h+t,j,w])}
    M[d]=-centre(1+j+4*A*a*d*w-h)*d
    assert all(min(map(weight,r))>=weight(k.LM) for k,r in M.items())
    edge(Y,Z,M)
    assert small(Y,2)==-9*t-9*j-3*h*(g+h)+3*v
    B=zero
    for i in range(2,n+1):
        B+=part(subB(small(Y,i),B,i),i)/9
    assert not subB(small(Y,n),B,n)
    def proj(q):return subB(small(q,n),B,n)
    D={k:proj(z)for k,z in M.items()if k!=t}
    Q=proj(M[t])-derivative(B,D,n)
    W=proj(Z)-24*Q
    def shift(z,r):return small(derivative(z,D,n)-r*z,n)
    T=shift(Q,4+g-7*h/3)
    U=shift(W,5)
    T7=shift(T,6)
    rows=[Q,W,T,U,T7]
    assert [min(map(weight,q))for q in rows]==[4,5,6,6,7]
    assert [len(leading(q))for q in rows]==[11,16,28,28,49]
    print('PASS implicit solution for B, five leading weights 4 5 6 6 7, counts 11 16 28 28 49')
    return rows

def lex(rows,vars,sub):
    return sp.groebner([q.compose(sub).as_expr()for q in rows],
        *[z.as_expr()for z in vars],domain=sp.QQ,order='lex')
def cone(rows):
    Q,W,T,U,T7=map(leading,rows)
    assert not Q.compose({g:zero,h:zero})-(45*j*j-5*v*v)/27
    assert [T.compose({g:zero,h:zero,j:one,v:one*s})for s in (3,-3)]==[-32*one/9,-208*one/9]
    m={g:zero,h:one}
    assert Q.compose(m)==-(v-3*j-1)*(15*j+5*v+3)/27
    assert W.compose(m)==40*(v-3*j-1)*(v+3*j-1)/27
    m[v]=3*j+1
    f=3*j*j-3*j-1
    l=858*j*j+123*j-25
    assert T.compose(m)==-16*(2*j+1)*f/27
    assert T7.compose(m)==4*(2*j+1)*l/81
    assert sp.gcd(f.as_expr(),l.as_expr())==1
    G=lex([Q,W,T,U],[v,j,h],{g:one})
    F=2*j+h*h+h
    tests=[3*(v-j)-h*(38*h*h+33*h+1)*F,j*F,h*h*(h+1)*(2*h+1)*F]
    for z in tests:assert G.reduce(z.as_expr())[1]==0
    assert len(G.polys)==3
    pt={g:one,h:-one/2,j:zero,v:-one/4}
    mat=[[q.diff(s).compose(pt)for s in (h,j,v)]for q in (Q,W,T)]
    assert det(mat)==one/243
    print('PASS projective directions, three lexicographic consequences, simple ray determinant 1/243')

def interior(rows):
    Q,W,T,U=rows[:4]
    c=-(1+g)/2
    a1=(1+g)*(3*g-2)/4
    b1=9*g*(g+1)/4
    def val(x):return x.compose(h,one).compose({j:c,v:c})
    def lin(x):return a1*val(x.diff(j))+b1*val(x.diff(v))
    def sec(x):return (a1*lin(x.diff(j))+b1*lin(x.diff(v)))/2
    def line(z,n):
        x,y,r=[part(z,k)for k in range(n,n+3)]
        assert not val(x) and not val(y)+lin(x)
        return [val(x.diff(j)),val(x.diff(v)),-val(r)-lin(y)-sec(x)]
    q,w0,t0,u0=[line(z,n)for z,n in zip([Q,W,T,U],[4,5,6,6])]
    def minor(x,y):return x[0]*y[1]-x[1]*y[0]
    m,n=minor(q,w0),minor(q,t0)
    assert m==16*g*(g+1)*(41*g**2+54*g+10)/81
    assert n==-2*(g+1)*(171*g**4-76*g**3-532*g**2-452*g-140)/729
    assert sp.degree(sp.gcd(m.as_expr(),n.as_expr()))==1
    F=81*g**6-552*g**5-2552*g**4-2964*g**3-872*g**2-48*g+40
    H=(g*g-2*g-2)*(3*g*g+2*g+2)
    assert det([q,w0,t0])==8*d*w*g*(g+1)**3*F/2187
    assert det([q,w0,u0])==-128*d*w*g**3*(g+1)**3*H/27
    assert sp.gcd(F.as_expr(),(g*g*H).as_expr())==1
    print('PASS common first correction, two minors, two compatibility determinants and gcds')

def plane(z,n,k,order):
    # Divide by g^n after p=(h-k)g, chi=j g^2, V=v g^2.
    return sum((g**l*part(z,n+l).compose(g,one).compose(h,h-k)
            for l in range(order+1)),zero)
def exterior(rows,k):
    Q,W,T=rows[:3]
    def tilt(z,n):return cut(plane(z,n,k,2),3,[3,4,25])
    q=tilt(Q,4)
    m=cut(q.diff(v),0,[3,4,25,0])
    assert m==(-one/9 if k==0 else one/27)
    V=zero
    def trunc(q):return cut(cut(q,2,[0]),3,[4,25])
    for _ in range(6):
        V-=trunc(q.compose(v,V))*power(m,-1)
    assert not trunc(q.compose(v,V))
    rows=[trunc(tilt(y,n).compose(v,V)) for y,n in ((W,5),(T,6))]
    assert all(not cut(y,1,[4,25])for y in rows)
    W,T=[cut(y,2,[4,25])for y in rows]
    if k==0:
        assert W.compose(g,zero)==-656*j*(h+2*j)/9
        assert T.compose(g,zero)==38*j*(h+2*j)/9
        assert [z.compose({h:one,j:zero,g:zero})for z in rows]==[-272*one/27,17*one/27]
    else:
        assert W.compose(g,zero)==-16*(h-5*j)*(h-2*j)/3
        assert T.compose(g,zero)==2*(16*h-5*j)*(h-2*j)/27
    a0=one*(4*k-2)
    x=a0
    obs=W.compose(j,one)
    inv=power(obs.diff(h).compose({h:a0,g:zero}),-1)
    for r in (1,2):
        x-=cut(obs.compose(h,x),r,[0])*inv
    assert not cut(obs.compose(h,x),2,[0])
    assert cut(x,1,[0])==a0+(-3 if not k else 5)*g
    assert cut(T.compose(j,one).compose(h,x),2,[0])==d*w*g*g*(-6*one/41 if not k else 58*one/9)
    print('PASS exterior',k,'quadratic part, exceptional direction and residual',('-6/41' if not k else '58/9'))

if __name__=='__main__':
    raw=base.position()
    Y,vel=u.make(raw,base.chart(raw))
    rows=build(Y,vel)
    cone(rows)
    interior(rows)
    for k in [0,1]:exterior(rows,k)
