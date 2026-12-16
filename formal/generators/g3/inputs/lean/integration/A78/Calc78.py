from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'A72'))
from Simple72 import *
def grad(m,F):
    i,j=grade(m,F)
    n=sum(m//B**k%B for k in (17,18,19,20,21,22,34))
    return i+2*j,j-n,n
C=symbol=S.Symbol("Z")
def extract(F,n,J):
    cnt=Counter()
    for m in F[3]:
        N,j,x=grad(m,F)
        cnt[N,x+j,j]+=1
    print('max N,Jtot,J',*(max(z[i] for z in cnt) for i in range(3)))
    print("excess",[(z,cnt[z]) for z in cnt if z[0]>n or z[2]>J or z[1]>J+(n-2*J)//2+1])
    for N,H,j in sorted(cnt):
        if j!=J or N!=n:continue
        A=N-2*H
        G=(*F[:3],{m:t for m,t in F[3].items() if grad(m,F)==(N,j,H-j)})
        ff=face(G,A,H).subs({b:c/a,wj[0]:-w*w-c+S.Symbol("s")},simultaneous=True)
        print("top",A,H,S.factor(ff))
if __name__=='__main__':
    for F,n,j in zip([p,dp,h,ans],[8,10,10,10],[2,3,3,4]):
        extract(F,n,j)
