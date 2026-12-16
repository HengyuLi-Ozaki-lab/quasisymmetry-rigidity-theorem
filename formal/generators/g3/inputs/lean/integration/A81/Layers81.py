from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'A78'))
from Calc78 import *
def layers(F,n,J):
    x,y,d,e,f,q,z,r,M,N=S.symbols("x y d p f q z r M N")
    sub=dict(zip(jets,[k/(2*a) for k in [x,d,f,z,M]]))
    sub.update(dict(zip(wj,[y-w**2-a*b,e,q,r,N])))
    cnt=Counter(grad(m,F)[:2] for m in F[3])
    for i,j in sorted(cnt,reverse=True):
        if j<J-1 or (j<J and i<n):continue
        v=0
        for m,t in F[3].items():
            if grad(m,F)[:2]!=(i,j):continue
            g=S.Rational(t,F[2])*a**-F[1]
            for l in range(36):
                if m//B**l%B:g*=vars[l]**(m//B**l%B)
            v+=g
        print(i,j,S.factor(v.subs(sub)))
if __name__=='__main__':
    for name,F,n,j in zip("PDHG",[p,dp,h,ans],[8,10,10,10],[2,3,3,4]):
        print(name)
        layers(F,n,j)

