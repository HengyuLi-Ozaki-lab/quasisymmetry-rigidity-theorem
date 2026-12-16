"""The two nonzero centres, using Taylor projection on one free coordinate.

Check the full quadratic coefficients, two pure cubic coefficients and the
highest d-power at the last stationary centre. The regular and singular
calculations use the same polynomial input. E is an unused slot for B.
"""
from math import prod
import null_unit as u
from null_unit import R,sp,g,h,t,E,v,j,a,b,d,w,A,L,K,I,zero,one,base,det,cut
from null_data import read
if not __debug__:raise RuntimeError('enable assertions')
power=base.power
ell=a*d
s=A*ell
J=I*(3*L-K)
def divide(y,z):
    if not y:return zero
    # Clear possible Laurent powers before exact division.
    l=[-min(min(m[k]for m in y),0)+min(m[k]for m in z)for k in range(R.ngens)]
    m=R.from_dict({tuple(l):sp.QQ_I.one})
    q,r=(y*m).div(z)
    assert not r
    return q*power(m,-1)
def projected(Y,vel,idx):
    n=3 if idx==1 else 2
    keys,x,sc,y0,rate=u.local(Y,vel,idx,n)
    z=u.local(read(),vel,idx,n)[3]
    # At n=3 the omitted chi^3-terms are immaterial. When we use the
    # pure E^3 coefficient, A is set to zero. We do not use [A^3]Z.
    def dx(y):return cut(base.deriv(y,rate),n,sc)
    def line(y):return [cut(y.diff(k),0,sc)for k in keys]
    y1=dx(y0)
    M=[line(y0),line(y1),[one,zero,one]]
    D=det(M)
    assert D==(3*g**3*(2*g-1) if idx==1 else h**3*(h+3))
    def adjoint(r):
        C0=det([line(r),M[1],M[2]])
        C1=det([M[0],line(r),M[2]])
        q=D*r-C0*y0-C1*y1
        assert not cut(q,1,sc)
        return q
    return keys,rate,M,D,[y0,y1,adjoint(dx(y1)),adjoint(z)]

def substitute(y,sub,n):
    """Substitute series for the displacements and cut in (E,A)."""
    bins={}
    ids=[R.gens.index(k) for k in sub]
    for m,c in y.items():
        if m[7]>n:continue
        e=list(m)
        for i in ids:e[i]=0
        b=tuple(m[i]for i in ids)
        bins.setdefault(b,{})[tuple(e)]=c
    out=zero
    for b0,r in bins.items():
        q=R.from_dict(r)
        for k,nk in zip(sub,b0):
            for _ in range(nk):q=cut(q*sub[k],n,[2,7])
        out+=q
    return out

def solve(keys,M,D,rows,B,order):
    sub={k:zero for k in keys}
    for level in range(1,order+1):
        rhs=[-substitute(q,sub,level)for q in rows[:2]]+[B if level==1 else zero]
        for k in range(3):
            mat=[r[:k]+[c]+r[k+1:]for c,r in zip(rhs,M)]
            sub[keys[k]]+=divide(det(mat),D)
    assert all(not substitute(q,sub,order)for q in rows[:2])
    assert sub[keys[0]]+sub[keys[2]]==B
    return sub

def coefficient(y,i,n):
    return R.from_dict({m[:i]+(0,)+m[i+1:]:c for m,c in y.items()if m[i]==n})
def stationary(y):
    q={}
    for m,c in y.items():
        e=(0,*m[1:])
        q[e]=q.get(e,0)+c*(-1 if m[0]%2 else 1)
    return R.from_dict(q)

def curve_one(Y,vel):
    keys,rate,M,D,rows=projected(Y,vel,1)
    sub=solve(keys,M,D,rows,E,1)
    Q,Z=[substitute(q,sub,2)for q in rows[2:]]
    assert Q==18*s*ell*g**4*(g+1)*(-19*E+s*((16*g+19)*w-19*ell))
    assert Z==16*s*ell*g**3*(-(32*g+41)*(E+s*ell)+s*(g+1)*(26*g+41)*w)
    assert Z-Q*power(9*g,-1)*16==48*s*ell*g**3*(2*g-1)*(E+s*ell-s*(g+1)*w)
    pure=[q.compose(A,zero)for q in rows]
    second=solve(keys,M,D,pure,E,2)
    assert [substitute(q,second,3)for q in pure[2:]]==[-459*g**3*E**3,-816*g**2*E**3]
    print("PASS I, quadratic terms and cubic cancellation")
    fixed=[stationary(q)for q in rows]
    mat=[[stationary(c)for c in row]for row in M]
    use=solve(keys,mat,stationary(D),fixed,-s*ell,2)
    target=[2*I*(4*L-K)-2*ell+2*w,-6*I*(4*L-K)+2*ell-6*w,-2*I*(4*L-K)+ell-2*w]
    assert [cut(use[k],1,[7])for k in keys]==[s*z for z in target]
    print("PASS I, all three stationary first corrections")
    top=substitute(fixed[2],use,3)*power(54*s**3*w,-1)
    assert all(m[8]in (0,1,2) and all(e==0 for e in m[:8]+m[25:]) for m in top)
    assert coefficient(top,8,2)==72*a*a
    print('PASS g=-1, stationary cubic has top term 72(ad)^2 after normalization')

def curve_two(Y,vel):
    keys,rate,M,D,rows=projected(Y,vel,2)
    sub=solve(keys,M,D,rows,E,1)
    db=substitute(rate[keys[0]]+rate[keys[2]],sub,1)
    assert db==2*(1-h)*E+s*((h-1)*w-ell)
    Q,Z=[substitute(q,sub,2)for q in rows[2:]]
    assert coefficient(Q,2,2)==-8*h**5*(h**3+3*h*h-9*h+4)
    # h and t slots below mean p and q of the manuscript.
    C=h**3+h*h-5*h
    obs=-(C+3)*t*t-(C-1)*t*w-(C+2)*J*t+2*J*w-2*a*b
    obs+=3*ell*power(4*h*h,-1)*((11*h-3)*w-(2*h**4-12*h*h+15*h-13)*t)
    B=s*(w-ell+h*t)
    assert 2*(h+3)*Q.compose(E,B)+3*h*Z.compose(E,B)==16*s*s*h**7*(h+3)*obs
    assert obs.compose(t,-w)==-4*w*w-2*a*b+J*w*(C+4)-3*ell*(1-h)*w*(C+8)*power(2*h*h,-1)
    print("PASS II, first variation, quadratic elimination, constant-parameter identity")

if __name__=='__main__':
    rows=base.position()
    Y,vel=u.make(rows,base.chart(rows))
    curve_one(Y,vel)
    curve_two(Y,vel)
