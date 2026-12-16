from pathlib import Path
import sys, math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'A138'))
from Base138 import *
E=z*g*g
B=g+1+E
X=x-z*g
V=v+1+2*z*g
p=g*v-1+E
# subtracted pure orbit and e=0 solutions
uc=-v-2*x-1+z*g*(1+E)
fc=(1-g*v)*(2*x+1)+v
lc=-g*v*x+2*(v+2*x+1)
# Vpure=1-e, Fpure=1-4e+e², Lpure=e(1+e)^2
# fcpure=e*(1+2zg)+(1-e)/g, lcpure=-(1-e)zg
fc+=z*g*(-3+E)-E*(1+2*z*g)
lc+=z*g*((1+E)**2+1-E)
basevars=[u-uc,f-fc,l-lc,p*X,p*V,z*X,z*V,z*B,z*A]
def trim(q):
    return R.from_dict({m:c for m,c in q.items() if m[7]==0 or m[2]==0 or (m[7]==1 and m[2]==1)})
def base(q):return subst(q,{x:zero,v:-one,g:-one,z:zero,A:zero,u:zero,l:zero,f:-one})
def den(q):return math.lcm(*(int(t.denominator) for c in q.values() for t in (c.x,c.y)))
def peel(q,h,t):
    idx=R.gens.index(t)
    out=zero
    while q.diff(t):
        top=R.from_dict({m:c for m,c in q.items() if m[idx]})
        tr=top*inv(t*h.diff(t))
        out+=tr
        q=trim(q-h*tr)
    return out,q
def split(q):
    q=trim(q)
    co=[zero]*9
    for j,t in [(1,f),(2,l),(0,u)]:
        co[j],q=peel(q,basevars[j],t)
    free=coeff(q,0)
    # divide by gv-1
    out=zero
    while True:
        top=R.from_dict({m:c for m,c in free.items() if m[0] and m[3]})
        if not top:break
        tr=top*inv(g*v)
        free-=top-tr
        out+=tr
    assert not free,free
    co[3],out=peel(out,x,x)
    co[4],out=peel(out,v+1,v)
    assert not out,out
    q=trim(q-basevars[3]*co[3]-basevars[4]*co[4])*inv(z)
    assert all(m[2]>=0 for m in q)
    co[8]=R.from_dict({m:c for m,c in q.items() if m[7]})*inv(A)
    q-=A*co[8]
    co[5],q=peel(q,X,x)
    co[6],q=peel(q,V,v)
    while q.diff(z):
        top=R.from_dict({m:c for m,c in q.items() if m[2]})
        tr=top*inv(z*g*g)
        q-=tr*B
        co[7]+=tr
    assert not q,q
    assert all(min(m[:10])>=0 and min(m[11:])>=0 for k in co for m in k),[s for s in co if any(min(m[:10])<0 or min(m[11:])<0 for m in s)]
    return co
names='UFLMNXVBA'
def get(q):
    cc=split(q)
    print('length',len(trim(q)),[len(t) for t in cc], 'den',[den(t) for t in cc],flush=True)
    print('matrix',[str(base(t).as_expr()) for t in cc],flush=True)
    assert not trim(q-sum((t*s for t,s in zip(cc,basevars)),zero))
    return cc
allq=[p0,m0,n0]+[der(basevars[j]) for j in [0,3,4,5,6,7,8]]
rows=[get(q) for q in allq]
print('PASS')

