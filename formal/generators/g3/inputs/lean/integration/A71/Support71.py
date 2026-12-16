from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'A68'))
from Top68 import *
def wt(i):return i-16 if 17<=i<=22 else i-23 if 23<=i<=28 else 7 if i==34 else 6 if i==35 else 0
def grade(m,p):
    return sum(m//B**i%B for i in [0,17,18,19,20,21,22,34])-p[1],sum(wt(i)*(m//B**i%B) for i in range(36))
def face(p,I,J):
    q=0
    for m,v in p[3].items():
        if grade(m,p)!=(I,J):continue
        z=S.Rational(v,p[2])*a**-p[1]
        for i in range(36):
            if m//B**i%B:z*=vars[i]**(m//B**i%B)
        q+=z
    return S.factor(q)
if __name__=="__main__":
    for n,p in zip("PHG",inputs()):
        stats=Counter(grade(m,p) for m in p[3])
        print(n,sorted(stats.items(),reverse=True))
        J=max(j for _,j in stats)
        I=max(i for i,j in stats if j==J)
        print(n,I,J,max(i+2*j for i,j in stats),face(p,I,J))

