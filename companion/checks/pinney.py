"""Transverse orders two through five in the permanently singular case.

The coefficient ring is Q[u,u^-1,c,c^-1,M,M^-1,t,profiles,v] modulo
v^2=M u-u^2-c^2. A disc polynomial is a dictionary indexed by (i,j).
The curl uses the antisymmetrized derivatives of the field directly.
No earlier jet expansions, projections or saved tables are inputs.
"""
from functools import cache
from sympy.polys.rings import ring
import sympy as sp
if not __debug__: raise RuntimeError('Run without -O')
pars=('u v c M t p pp rr K a b d A B C D n h2 j30 j21 j12 j03 '
      'f40 f31 f22 f13 f04 k40 k31 k22 k13 k04 g50 g41 g32 g23 g14 g05 n3')
R,*g=ring(pars,sp.QQ)
u,v,c,M,t,P0,P1,P2,K,a,b,d,fa,fb,fc,fd,n,h2=g[:18]
one,zero=R.one,R.zero
def inv(p):
    [(m,x)]=p.items()
    return R.from_dict({tuple(-j for j in m):1/x})
iu,ic,iM=map(inv,(u,c,M))
conic=M*u-u**2-c**2
def red(f):
    # Applied after every binary product of reduced entries.
    high={}
    low={}
    for j,h in f.items():
        if j[1]<2:low[j]=h
        else:
            assert j[1]==2
            high[(j[0],0,*j[2:])]=h
    return R.from_dict(low)+R.from_dict(high)*conic if high else f
def D(f):
    return red(2*v*f.diff(u)+(M-2*u)*f.diff(v))

def add(*terms):
    out={}
    for value in terms:
        for ij,h in value.items():
            out[ij]=out.get(ij,zero)+h
    return {ij:h for ij,h in out.items() if h}
def scale(a,p):return {ij:red(a*h) for ij,h in p.items() if a and h}
def times(f,g,n,exact=False):
    out={}
    for (j,k),a0 in f.items():
        for (h,l),b0 in g.items():
            total=j+k+h+l
            if total==n or (not exact and total<n):
                key=j+h,k+l
                out[key]=out.get(key,zero)+a0*b0
    return {ij:red(h) for ij,h in out.items() if h}
def block(p,n):return {ij:f for ij,f in p.items() if sum(ij)==n and f}
def partial(p,i):
    return {(j-(i==0),k-(i==1)):h*(j,k)[i] for (j,k),h in p.items() if (j,k)[i]}
def integrate(p,i):
    return {(j+(i==0),k+(i==1)):h/((j,k)[i]+1) for (j,k),h in p.items()}
def vector(f,r):return [partial(h,r) for h in f]
U0={(0,0):one}
X={(1,0):one}
Y={(0,1):one}
def angular(f):
    return add({(j-1,k+1):j*c*h for (j,k),h in f.items() if j},
               {(j+1,k-1):-k*ic*h for (j,k),h in f.items() if k})
def dot(f,g,n):
    def term(i,j):return times(f[i],g[j],n,True)
    return add(term(0,0),scale((M-u)*ic**2,term(1,1)),scale(u,term(2,2)),
               scale(-v*ic,add(term(1,2),term(2,1))))
def flow(f):
    T,U,V=f
    def deriv(t):return {ij:D(h) for ij,h in t.items()}
    return [add(U0,deriv(T),scale(-1,U)),
            add(deriv(U),scale(-c-t*u,V),scale(u,T),scale(t*v*ic,U)),
            add(deriv(V),scale(ic+t*(M-u)*ic**2,U),scale(v*ic,T),scale(-t*v*ic,V))]
def volume(f,n):
    fs=flow(f)
    fx,fy=vector(f,0),vector(f,1)
    out=[]
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        area=add(times(fx[j],fy[k],n),scale(-1,times(fx[k],fy[j],n)))
        out.append(times(fs[i],area,n,True))
    return add(*out)
def field(f,profiles,n0):
    density,axial,_,_=profiles
    fs=flow(f)
    def divide(cols,J):
        rhs=add(times(axial,cols,n0),J)
        current={}
        for h in range(n0+1):
            residual=add(block(rhs,h),scale(-1,times(density,current,h,True)))
            current.update(residual)
        return current
    return fs,[divide(z,angular(k)) for z,k in zip(fs,f)]
def radial(f,profiles,n0):
    B=field(f,profiles,n0-1)[1]
    dilation=[{ij:h*sum(ij) for ij,h in t0.items()} for t0 in f]
    target=times(Y,integrate(block(profiles[3],n0-2),0),n0,True) if n0>2 else {}
    return add(dot(B,dilation,n0),scale(-1,target))
def longitudinal(f,profiles,n0):
    fs,B=field(f,profiles,n0)
    return add(dot(B,fs,n0),scale(-1,block(profiles[2],n0)))
def curl(f,profiles,n0):
    B=field(f,profiles,n0)[1]
    row=dot(vector(B,0),vector(f,1),n0-1)
    other=dot(vector(B,1),vector(f,0),n0-1)
    return add(row,scale(-1,other),scale(-1,block(profiles[3],n0-1)))
def fraction_hp(h,s):
    # Substitute only in the profile constants, whose exponents are nonnegative.
    if not s:return h
    vals={g.index(x):y for x,y in s.items()}
    out=zero
    for m,a0 in h.items():
        val=R.ground_new(a0)
        new=list(m)
        for j,x0 in vals.items():
            if m[j]:
                val*=x0**m[j]; new[j]=0
        out+=val*R.from_dict({tuple(new):sp.QQ.one})
    return out
def coefficients(su):
    psi={(2,0):-ic/2,(0,2):-c/2}
    psi2=times(psi,psi,4)
    pres={(2,0):P0,(1,1):P1,(0,2):P2}
    def hom(j,idx):return {(j-k,k):g[idx+k] for k in range(j+1)}
    m2=hom(2,9)
    m3,m4=hom(3,18),hom(4,27)
    f3,f4,f5=hom(3,12),hom(4,22),hom(5,32)
    lam=2*t
    c1=-(K+lam)/2
    density=add(U0,scale(-1,X),m2,m3,m4)
    axial=add(U0,X,m2,pres,scale(c1,psi),m3,f3,m4,f4,f5)
    norm=add(U0,scale(c1,psi),scale(h2,psi2))
    target=add(scale(lam,U0),scale(K,X),
        scale(lam,m2),scale(-c1,pres),scale(-n,psi),
        scale(lam,m3),scale(-c1,f3),scale(n-c1*c1-4*h2,times(X,psi,3)),
        scale(lam,m4),scale(-c1,f4),scale(c1*c1-n,times(m2,psi,4)),
        scale(-2*h2,times(pres,psi,4)),scale(-g[-1],psi2))
    return [{ij:fraction_hp(h,su) for ij,h in t0.items()} for t0 in (density,axial,norm,target)]

def position(maximum,su,verify=True):
    f=[{},X.copy(),Y.copy()]
    prof=coefficients(su)
    assert not curl(f,prof,1)
    rows={}
    for j in range(2,maximum+1):
        f[0]=add(f[0],scale(-one/j,radial(f,prof,j)))
        f[1]=add(f[1],scale(one/2,longitudinal(f,prof,j)))
        rhs=add(block(prof[0],j-1),scale(-1,volume(f,j-1)))
        f[2]=add(f[2],integrate(rhs,1))
        defect=curl(f,prof,j)
        pivot=defect.get((j-2,1),zero)
        f[2]=add(f[2],{(j,0):-pivot*iu*ic/(j*(j-1))})
        actual=curl(f,prof,j)
        assert (j-2,1) not in actual
        if verify:
            assert not radial(f,prof,j)
            assert not longitudinal(f,prof,j)
            assert volume(f,j-1)==block(prof[0],j-1)
        out={}
        for (ix,iy),poly in actual.items():
            for mon,co in poly.items():
                key=mon[0],mon[1],iy
                assert ix+iy==j-1
                out.setdefault(key,{})[(0,0,*mon[2:])]=co
        rows[j]={ij:R.from_dict(k0) for ij,k0 in sorted(out.items())}
        print('order',j,'position terms',sum(len(h) for z in f for ij,h in z.items() if sum(ij)==j),
              'curl rows',len(out),flush=True)
    return rows
def lower():
    L2=position(2,{})[2]
    assert L2=={(0,0,0):-K+2*M*(P0-1)*ic+M*t*ic**2-M*P2*ic**3+6*t+2*t*t*ic,
                (0,1,0):-3*P1*ic**2,(1,0,0):3*P2*ic**3-3*(P0-2)*ic}
    su={P1:zero,P2:c*c*(P0-2),K:M*P0*ic+M*t*ic**2+2*t*t*ic+6*t}
    assert all(not fraction_hp(q,su) for q in L2.values())
    L3=position(3,su)[3]
    pressure=one/2-t*ic-M*t*t*ic**2/2
    mix=c**2*(fb-3*b)
    assert L3[-1,0,0]==4*c*(P0-pressure)
    assert L3[0,1,2]==3*ic*ic*(fd-mix)
    # Cramer's rule works in the Laurent coefficient ring.
    modes=[(0,0,2),(1,0,2),(0,0,0),(1,0,0)]
    params=[fa,fc,a,n]
    equations=[fraction_hp(L3[key],{P0:pressure}) for key in modes]
    matrix=[[f.diff(x) for x in params] for f in equations]
    rhs=[-fraction_hp(f,{x:zero for x in params}) for f in equations]
    assert all(row==sum((p*q for p,q in zip(coeff,params)),zero)-r0
               for row,coeff,r0 in zip(equations,matrix,rhs))
    def det(rows):
        if len(rows)==1:return rows[0][0]
        return sum(((-1)**j*v0*det([z[:j]+z[j+1:] for z in rows[1:]])
                    for j,v0 in enumerate(rows[0]) if v0),zero)
    assert matrix==[[zero,-2*M*ic,zero,-c/2],[-3*c,3*ic,8*c,zero],
                     [3*M*ic,-M*ic**3,-8*M*ic,-ic/2],[-3*ic,3*ic**3,12*ic,zero]]
    D0=det(matrix)
    assert D0==-24*M*ic**2
    sub={P0:pressure,fd:mix}
    for j0,var in enumerate(params):
        sub[var]=inv(D0)*det([z[:j0]+[b0]+z[j0+1:] for z,b0 in zip(matrix,rhs)])
    assert all(not fraction_hp(q,sub) for q in L3.values())
    print('PASS first two orders. The only four by four division has determinant',D0.as_expr())
    su={x:fraction_hp(vv,sub) for x,vv in su.items()}|sub
    return su
def higher():
    rows=position(5,lower())
    assert not rows[2] and not rows[3]
    assert len(rows[4])==11 and len(rows[5])==33
    return rows[4],rows[5]

if __name__=='__main__':
    P,Q=higher()
    print('PASS higher rows',len(P),len(Q))
