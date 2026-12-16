from pathlib import Path
import sys
sys.path.insert(0,'../W4h')
from Obstruct import *
def dd(m):return sum(m[4:7])+m[8]
def both(q,n=2):return R.from_dict({m:c for m,c in q.items() if min(deg(m),dd(m))<=n})
def low2(q):
    acc=zero
    for m,c in q.items():
        if min(m[7],m[8])>2:continue
        b0=m[0]-m[1]-2*m[2]-m[3]
        acc+=both(R.from_dict({(b0,0,m[2],0,*m[4:]):c})*exp(f+z,m[1])*exp(1+l-z,m[3]))
    k=zero
    for m,c in acc.items():
        i0=2-min(deg(m),dd(m))
        b0=m[0]+2
        assert b0>=i0,(m,c)
        for i in range(i0+1):
            val=(1,m[0],m[0]*(m[0]-1)//2)[i]
            if val:k+=R.from_dict({(0,*m[1:]):c})*val*exp(-one-z,b0-i)*exp(u-f-l,i)
    return k
new={k:low2(q) for k,q in rows.items()}
vel=dict(zip(drive.keys(),[new[j] for j in ['X','Z','P','E','A','D','W']]))
def apply(q,m=1):return sum((v*q.diff(k) for k,v in vel.items()),zero)+m*C0*q
Fnew=new['F']
Gnew=both(apply(Fnew))
Hnew=both(apply(Gnew))
Qnew=M0*Hnew-M1*Fnew-M2*Gnew
Jnew=both(apply(Qnew,2))
def show(k,q):
 print(k,len(q),sorted(set((deg(m),dd(m)) for m in q))[:18],flush=True)
for k,q0 in new.items():show(k,q0-low[k])
for k,q0 in zip(['FG','Q','J','cutG','cutH','cutJ'],[Fnew,Qnew,Jnew,apply(Fnew)-Gnew,apply(Gnew)-Hnew,apply(Qnew,2)-Jnew]):show(k,q0)
assert not both(Qnew,1) and not both(Jnew,1)
def replaced(q,n,s=0):
 if not q:return zero
 if n==0:
    a0=R.from_dict({m:c for m,c in q.items() if m[8]+s<3})
    if a0:
       more=peelCore(a0)
       assert s<3
       return q-a0+A*replaced(more[0],0,s)+sum((replaced(c,0,s+1)*t for c,t in zip(more[1:],[u,f,l])),zero)
    return q
 return sum((replaced(v,n-1,s+(i>0))*t for i,(v,t) in enumerate(zip(peelCore(q),[A,u,f,l]))),zero)
rr={}
for key,q0 in rows.items():
 q=q0*R0-back(new[key])
 assert all(sum(m[4:7])==0 for m in q)
 r0=replaced(q,3)
 show('proxy'+key,r0)
 assert all(min(m)>=0 and min(deg(m),dd(m))>=3 for m in r0)
 assert subst(r0,{u:X,f:V,l:B})==q
 rr[key]=r0

