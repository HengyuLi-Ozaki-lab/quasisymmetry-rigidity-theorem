"""Ordinary axis equations from position coefficients.

This implementation uses polynomials in the transverse variables as small
dictionaries of Laurent polynomials in independent arclength jets. It reads
no previously expanded rows. Only k and a have inverses. Each curl is formed
by differentiating B before pairing it with the other position column.
"""
from functools import lru_cache
import hashlib
import sympy as sp
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("Run without -O")
symbols = ('k S a b lam K P0 P1 P2 m0 m1 m2 f0 f1 f2 f3 n2 '
           'k1 k2 k3 k4 k5 k6 S1 S2 S3 S4 S5 S6')
A,*gen = ring(symbols, sp.QQ)
k,S,a,b,lam,K,P0,P1,P2,m0,m1,m2,f0,f1,f2,f3,n2=gen[:17]
ks=[k]+gen[17:23]
ss=[S]+gen[23:29]
one=A.one
zero=A.zero

def inverse(u):
    assert u==k or u==a
    return A.from_dict({tuple(-n for n in u.LM):sp.QQ.one})
ik,ia=inverse(k),inverse(a)
def D(p):
    assert not p.diff(ks[-1]) and not p.diff(ss[-1]),"jet order exceeded"
    return sum((p.diff(z)*w for jets in (ks,ss) for z,w in zip(jets,jets[1:])),zero)

def plus(*fs):
    out={}
    for f in fs:
        for ij,c in f.items():
            out[ij]=out.get(ij,zero)+c
    return {ij:c for ij,c in out.items() if c}

def times(c,f):
    return {ij:c*p for ij,p in f.items() if c and p}

def product(f,g):
    ans={}
    for (i,j),v in f.items():
        for (m,n),w in g.items():
            if i+j+m+n<=3:
                ij=(i+m,j+n)
                ans[ij]=ans.get(ij,zero)+v*w
    return {ij:c for ij,c in ans.items() if c}

def dot(F,G):
    return plus(*(product(f,g) for f,g in zip(F,G)))

def cross(F,G):
    return [plus(product(F[i],G[j]),times(-1,product(F[j],G[i]))) for i,j in [(1,2),(2,0),(0,1)]]

def part(f,d):
    return {ij:c for ij,c in f.items() if sum(ij)==d}

def partial(f,r):
    return {(i-(r==0),j-(r==1)):v*(i,j)[r] for (i,j),v in f.items() if (i,j)[r]}

origin={(0,0):one}
X={(1,0):one}
Y={(0,1):one}
psi={(2,0):b/2,(0,2):a/2}
p={(2,0):P0,(1,1):P1,(0,2):P2}
M2={(2,0):m0,(1,1):m1,(0,2):m2}
gap3={(3,0):f0,(2,1):f1,(1,2):f2,(0,3):f3}
tau=(lam-a*ik**2-k**2*(b+a*S**2+ss[1]))/2
c1=-(lam+K)/2
M=plus(origin,times(-1,X),M2)
I=plus(origin,X,M2,p,times(c1,psi),gap3)
# M3 cancels in I/M. At degree three, choose both common entries zero.
dM=plus(origin,times(-1,M))
inverseM=plus(origin,dM,product(dM,dM),product(dM,product(dM,dM)))
assert product(M,inverseM)==origin
beta_s=plus(origin,times(c1,psi))
curl_target=plus({(0,0):lam},times(K,X),times(lam,M2),times(-c1,p),times(-n2,psi))
radial={(2,1):K/2}

def angular(f):
    return plus(times(-a,product(Y,partial(f,0))), times(b,product(X,partial(f,1))))

def columns(F):
    T,U,V=F
    F1,F2=[[partial(f,r) for f in F] for r in (0,1)]
    def d(f):return {ij:D(v) for ij,v in f.items()}
    Fs=[plus(origin,d(T),times(-k,U)),plus(d(U),times(k,T),times(-tau,V)),
        plus(d(V),times(tau,U))]
    B=[product(inverseM,plus(product(I,df),angular(f))) for f,df in zip(F,Fs)]
    return Fs,F1,F2,B

def curl(F,d):
    _,F1,F2,B=columns(F)
    deriv=[[partial(f,r) for f in B] for r in (0,1)]
    return part(plus(dot(deriv[0],F2),times(-1,dot(deriv[1],F1)),times(-1,curl_target)),d)

def residual(F,j,which):
    Fs,F1,F2,B=columns(F)
    if which==0:
        euler=[{ij:sum(ij)*v for ij,v in f.items()} for f in F]
        return part(plus(dot(B,euler),times(-1,radial)),j)
    if which==1:return part(plus(dot(B,Fs),times(-1,beta_s)),j)
    return part(plus(dot(Fs,cross(F1,F2)),times(-1,M)),j-1)

@lru_cache(None)
def rows():
    F=[{},times(ik,X),plus(times(k*S,X),times(k,Y))]
    assert not curl(F,0)
    out=[]
    for j in (2,3):
        F[0]=plus(F[0],times(-one/j,residual(F,j,0)))
        F[1]=plus(F[1],times(ik/2,residual(F,j,1)))
        F[2]=plus(F[2],{(m,n+1):-k*v/(n+1) for (m,n),v in residual(F,j,2).items()})
        u=curl(F,j-1)[(j-2,1)]*ik*ia/(j*(j-1))
        F[2]=plus(F[2],{(j,0):u})
        assert all(not residual(F,j,r) for r in (0,1,2))
        defect=curl(F,j-1)
        assert (j-2,1) not in defect
        out.extend(defect[ij] for ij in ([(1,0)] if j==2 else [(0,2),(2,0)]))
    return tuple(out)

@lru_cache(None)
def corrected():
    R,Y3,X3=rows()
    H=Y3-k**2*D(D(R))/6
    G=X3-k**2*S*ia*D(D(D(R)))/6
    return R,H,G

def fingerprint(p):
    h=hashlib.sha256()
    for m,c in sorted(p.items()):h.update(f'{tuple(map(int,m))} {c}\n'.encode())
    return h.hexdigest()

def verify():
    print('SymPy',sp.__version__)
    R,H,G=corrected()
    p=8*(ks[1]*ik-a*S)*ia*ik
    q=-4*k**2*(tau+a*ik**2-lam/2)*ia
    assert (R.diff(ks[3]),R.diff(ss[3]))==(p,q)
    assert H.diff(ks[4])==-a*S*k**2*p/6-a*q*ik**3
    assert H.diff(ss[4])==-a*S*k**2*q/6+a*k**3*p/4
    for name,p,expected in zip(['R','H','G'],[R,H,G],[(4,2),(5,3),(7,4)]):
        for m in p:
            assert all(n>=0 or i in (0,2) for i,n in enumerate(m))
        weights=tuple(max(sum((j%6+i)*n for j,n in enumerate(m[17:])) for m in p)
                      for i in (1,0))
        assert weights==expected
        print(name,len(p),'weights',*weights,'sha256',fingerprint(p))
    print('PASS longitudinal, radial, volume and curl pivots. All weights checked.')

if __name__=='__main__':verify()
