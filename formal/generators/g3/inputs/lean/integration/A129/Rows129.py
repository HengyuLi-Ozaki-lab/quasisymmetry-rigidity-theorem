"""Use only A81 packed input, without the CREST chart or its solved equations.
Laurent exponents are allowed during the substitution. The final support is checked.
"""
from pathlib import Path
import sys, math, itertools, sympy as sy
from sympy.polys.rings import ring
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'A81'))
import Syzygy81 as src
print(sys.version.split()[0],sy.__version__,flush=True)
R,g,x,z,v,u,f,l,A,d,w,a,b,lam,*pr=ring('g x z v u f l A d w a b lam '+' '.join('p'+str(j) for j in range(5,17)),sy.QQ_I)
def inv(q):
    (m,c),=q.items()
    return R.from_dict({tuple(-i for i in m):sy.QQ_I.one/c})
def exp(q,n):
    return q**n if n>=0 else inv(q)**(-n)
def cut(q,k=4):
    return R.from_dict({m:c for m,c in q.items() if m[0]<=k})
def level(q,k):
    return R.from_dict({m:c for m,c in q.items() if m[0]==k})
def shift(q,n):
    if not q:return R.zero
    return q*exp(g,n)
one=R.one
zero=R.zero
I=R.from_expr(sy.I)
Z=inv(A*d)
J=a*a*z*g*d
rho=2*a*A*d*z*g**2
R1=[(s*Z+h*J)/2 for s,h in zip((one,one,g*v,g*f),(one,g*x,g*u,g*l))]
R2=[-I*(s*Z-h*J)/2 for s,h in zip((one,one,g*v,g*f),(one,g*x,g*u,g*l))]
def conv(left,right,n):
    return sum((math.comb(n,i)*left[i]*right[n-i] for i in range(n+1)),zero)
def build():
    # i-th derivative times rho^i. k_i has the additional factor 1/k.
    W=[w]
    K=[one]
    Am=[A]
    X=[]
    for i in range(4):
        X.append(W[i]+inv(2*a)*R1[i])
        K.append(rho*conv(K,X,i))
        Am.append(-2*rho*conv(Am,X,i))
        if i<4:
            W.append(rho*(conv(Am,R2,i)+a*a*conv(Am,Am,i)-(a*b if not i else zero)-conv(W,W,i)))
    return [one,w*inv(a),a,b,lam,*pr]+[K[i+1]*inv(rho) for i in range(4)]+[None,None]+[wi*inv(a*rho) for wi in W[1:]]
slots=build()
def raw(H,n,scale):
    out=zero
    for m,c in H[3].items():
        ex=[m//src.B**j%src.B for j in range(36)]
        assert not any(ex[27:]) and ex[21]==ex[22]==0
        k,r,_=src.grad(m,H)
        h=src.grade(m,H)[0]
        assert h%2==0
        term=scale*exp(A,-h//2)*exp(rho,n-r)*inv(Z*J*g)*exp(a,-H[1])*sy.QQ(c,H[2])
        for j in range(1,27):
            if ex[j]:
                term=term*(slots[j]**ex[j])
        out+=term
    print('raw',n,len(H[3]),len(out),'min powers',tuple(min(m[i] for m in out) for i in range(10)),flush=True)
    print('leading',level(out,0).as_expr(),flush=True)
    assert all(min(m[:10])>=0 and min(m[11:])>=0 for m in out)
    print('complete support, max g power', max(m[0] for m in out),flush=True)
    return out
def make():
    return [raw(H,n,s) for H,n,s in zip((src.P,src.H,src.G),(2,3,4),(one,-I,one))]
if __name__=='__main__':
    for r in make():
        print('degree 1',level(r,1).as_expr())

