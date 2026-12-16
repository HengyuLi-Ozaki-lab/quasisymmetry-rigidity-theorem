"""Recover the Y^3 equation used at unit speed from the position recurrence.

The first three lower residuals give comparison points with ordinary.py.
Only the free X^4 coefficient of the last binormal component is immaterial.
The cut in X is delayed until after the radial correction: all five terms
of degree four in the tangential component are needed.
"""
from functools import lru_cache
import hashlib
from pathlib import Path
import sympy as sp
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("Run without -O")
symbols = ('k S a b lam K P0 P1 P2 m0 m1 m2 f0 f1 f2 f3 n2 '
           'k1 k2 k3 k4 k5 k6 S1 S2 S3 S4 S5 S6 m30 m31 m32 m33 f40 f41 f42 f43 f44 c2 k7 k8 S7 S8')
A,*gen = ring(symbols, sp.QQ)
k,S,a,b,lam,K,P0,P1,P2,m0,m1,m2,f0,f1,f2,f3,n2=gen[:17]
ks=[k]+gen[17:23]
ss=[S]+gen[23:29]
m30,m31,m32,m33,f40,f41,f42,f43,f44,c2=gen[29:39]
ks+=gen[39:41]
ss+=gen[41:43]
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

limit=4
def product(f,g):
    ans={}
    for (i,j),v in f.items():
        for (m,n),w in g.items():
            if i+j+m+n<=limit:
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
M3={(3,0):m30,(2,1):m31,(1,2):m32,(0,3):m33}
gap4={(4,0):f40,(3,1):f41,(2,2):f42,(1,3):f43,(0,4):f44}
M=plus(origin,times(-1,X),M2,M3)
I=plus(origin,X,M2,p,times(c1,psi),gap3,M3,gap4)
dM=plus(origin,times(-1,M))
inverseM=origin
for jj in range(4):inverseM=plus(origin,product(dM,inverseM))
assert product(M,inverseM)==origin
beta_s=plus(origin,times(c1,psi),times(c2,product(psi,psi)))
H2=plus(times(lam,M2),times(-c1,p),times(-n2,psi))
curl_target=plus({(0,0):lam},times(K,X),H2,times(lam,M3),times(-c1,gap3),times(n2-c1*c1-4*c2,product(X,psi)))
radial=plus({(2,1):K/2},{(r+1,s+1):q/(r+1) for (r,s),q in H2.items()})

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
    global limit
    limit=3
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
    print('degrees two and three, raw row sizes',*[len(x)for x in out])
    Fs=columns(F)[0]
    limit=4
    def take(t,n):return {m:c for m,c in t.items() if m[0]<=n}
    T=residual(F,4,0)
    F[0]=plus(F[0],times(-one/4,T))
    print('radial',*[len(x)for x in T.values()])
    U=take(residual(F,4,1),3)
    F[1]=plus(F[1],times(ik/2,U))
    print('normal',*[len(x)for x in U.values()])
    F1,F2=[[partial(y,r) for y in F] for r in (0,1)]
    # The arclength column at degree <=3 has not changed.
    V=take(part(plus(dot(Fs,cross(F1,F2)),times(-1,M)),3),2)
    F[2]=plus(F[2],{(m,n+1):-k*v/(n+1) for (m,n),v in V.items()})
    print('volume',*[len(x)for x in V.values()])
    # We need B through X^1 before the last transverse derivative.
    # Its angular term uses the position through X^2.
    out.append(curl([take(f,2) for f in F],3)[(0,3)])
    assert [len(q) for q in out]==[107,614,1743,4091]
    return tuple(out)

def fingerprint(q):
    h=hashlib.sha256()
    for m,c in sorted(q.items()):
        h.update(f'{tuple(map(int,m))} {c}\n'.encode())
    return h.hexdigest()

def tree_check():
    """Second construction in the original checkout, read only."""
    import sys
    from v1_depth import Circuit,rows as build
    c=Circuit()
    out=build(c)
    norm=dict(a=a,b=b,ik=ik,ia=ia,lam=lam,K=K,n2=n2,C2=c2)
    for name,lst in zip(('k','S','m2_','p2_','f3_','m3_','f4_'),
          (ks,ss,[m0,m1,m2],[P0,P1,P2],[f0,f1,f2,f3],[m30,m31,m32,m33],[f40,f41,f42,f43,f44])):
        for i,z in enumerate(lst):norm[name+str(i)]=z
    @lru_cache(None)
    def val(i):
        op,*args=c.nodes[i]
        if op=='var':return norm[args[0]]
        if op=='c':return one*sp.QQ.convert(args[0])
        x,y=map(val,args)
        return x+y if op=='+' else x*y
    for q,pos in zip(rows(),[0,1,2,4]):
        assert q==val(out[pos])
        print('PASS raw row',pos,len(q),'terms',fingerprint(q))

if __name__=='__main__':
    import sys
    if '--tree' in sys.argv:tree_check()
    else:
        for y in rows():print(len(y),fingerprint(y))
