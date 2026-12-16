"""Extract actual leading layers in the regular chart. The generator proposes identities."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'A59'))
from Split59 import *
import sympy as S
a,b,l,w,u,c=S.symbols("a b l w u c")
jets=[S.symbols("X"+str(i)) for i in range(1,7)]
wj=[S.symbols("w"+str(i)) for i in range(1,7)]
vars=[1,w/a,a,b,l,*S.symbols('p5:17'),*jets,*[x/a for x in wj],*S.symbols('p29:36')]
def layer(p):
    return Counter(sum(m//B**i%B for i in [0,17,18,19,20,21,22,34])-p[1] for m in p[3])
def extract(p,n):
    q=0
    for m,v in p[3].items():
        if sum(m//B**i%B for i in [0,17,18,19,20,21,22,34])-p[1]!=n:continue
        z=S.Rational(v,p[2])*a**-p[1]
        for i in range(36):
            if m//B**i%B:z*=vars[i]**(m//B**i%B)
        q+=z
    return S.factor(q.subs({b:c/a,wj[0]:-w*w-c-2*u},simultaneous=True))
if __name__=="__main__":
    P,H,G=inputs()
    for name,p in zip(["P","H","G"],[P,H,G]):
        cnt=layer(p)
        print(name,sorted(cnt.items(),reverse=True))
        for n in sorted(cnt,reverse=True)[:2]:
            f=extract(p,n)
            print(name,n,S.factor(f),flush=True)

