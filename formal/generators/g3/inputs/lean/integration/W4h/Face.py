from pathlib import Path
import sys
sys.path.insert(0,'../W4d')
from ExactW4d import *
# independent symbols X->u, Zc->f, p->l; base E->z
def deg(m):return sum(m[4:8])
def trimA(q,n=2):return R.from_dict({m:c for m,c in q.items() if deg(m)<=n})
def do(q, dg=0):
    k=zero
    for m,c in q.items():
        if m[7]>2:continue
        assert sum(m[4:7])==0
        b=m[0]+dg-m[1]-2*m[2]-m[3]
        k+=trimA(R.from_dict({(b,0,m[2],0,*m[4:]):c})*exp(f+z,m[1])*exp(1+l-z,m[3]))
    return k
def down(q,dg):
    k=zero
    g0= -one-z
    for m,c in q.items():
        b=m[0]
        v=min(dg,10)
        bt=b+dg
        cut=2-deg(m)
        assert b+v>=cut,(b,v,cut)
        d=R.from_dict({(0,*m[1:]):c})
        for i in range(cut+1):
            import math
            a=1 if i==0 else (b if i==1 else b*(b-1)//2)
            if a:k+=d*a*exp(g0,b+v-i)*exp(u-f-l,i)
    return k
def rep(k):
    for i in [1,2]:
        q=R.from_dict({m:c for m,c in k.items() if deg(m)==i})
        print('shape',i,len(q),'zdeg',q.degrees()[2], 'nz', min([m[0] for m in q] or [0]))
        if len(q)<170:print(str(q.as_expr())[:2100])
if __name__=='__main__':
    for name,q in zip('XZPH',[Xz,Zz,Pz,Fz]):
        t0=do(q,-2)
        print('probe',name)
        rep(t0)
        b=max(2-deg(m)-m[0] for m in t0)
        print('b',b)
        rep(down(t0,b))
