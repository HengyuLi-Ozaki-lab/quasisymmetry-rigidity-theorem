from pathlib import Path
import sys, math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'A139'))
from Split139 import *
import Split139
def cut140(q):
    return R.from_dict({m:c for m,c in q.items() if m[7]<2 or m[2]==0 and m[7]==2})
Split139.trim=cut140
def orbit(q):
    t=-(g+1)*inv(g*g)
    return subst(q,{A:zero,z:t,x:t*g,v:-1-2*t*g,u:subst(uc,{z:t,x:t*g,v:-1-2*t*g})})
def low(q):
    r=split(q)
    return [base(a) if j in [3,4] else orbit(a) for j,a in enumerate(r)]
def pretty(t):return [str(sy.factor(k.as_expr())) for k in t]
def poly(t):return sum((s*h for s,h in zip(t,basevars)),zero)
def comb(t,terms):
    return [t[j]+sum((k*r[j] for k,r in terms),zero) for j in range(9)]
def reduce(t):
    sc=R.from_expr(sy.gcd_list([q.as_expr() for q in t if q]))
    return [R.from_expr(sy.cancel(k.as_expr()/sc.as_expr())) for k in t],sc
cs=[low(q) for q in [p0,m0,n0]]

c,h,j=cs
dc=low(der(poly(c)))
hd=[t for t in h]
def reduce140(r):
    alpha=(r[1]-r[2])/2
    beta=(r[1]+r[2])/2
    gamma=r[0]-alpha*h[0]-beta*dc[0]
    out=comb(r,[(-gamma,c),(-alpha,h),(-beta,dc)])
    assert out[:3]==[zero]*3
    print('scale',list(map(len,[alpha,beta,gamma])))
    print('out',pretty(out))
    return out,[gamma,alpha,beta]
raw=[j]
red=[]
for i in range(3):
    q,r=reduce140(raw[-1])
    red.append((q,r))
    if i<2:raw.append(low(der(poly(q))))
q,r,t=[t[0] for t in red]


def err(q):
    out=[]
    for var,gen in [(A,A),(u,u-uc),(x,X),(v,V),(z,B)]:
        idx=R.gens.index(var)
        a1=zero
        while q.diff(var):
            top=R.from_dict({m:c for m,c in q.items() if m[idx]})
            tr=top*inv(var*gen.diff(var))
            q-=tr*gen
            a1+=tr
        out.append(a1)
    assert not q,str(q)[:120]
    return out
args=[p0,m0,n0,der(poly(c)),der(poly(q)),der(poly(r))]
def factor(row):
    raw=split(row)
    lowed=low(row)
    out=[]
    for j,rr in enumerate(raw):
        pure=rr-lowed[j]
        if j in [3,4]:
            raw1=[]
            for var,gen in [(z,z),(A,A),(x,x),(u,u),(v,v+1),(g,g+1)]:
                idx=R.gens.index(var)
                a1=zero
                while pure.diff(var):
                    top=R.from_dict({m:c for m,c in pure.items() if m[idx]})
                    tr=top*inv(var*gen.diff(var))
                    pure-=tr*gen
                    a1+=tr
                raw1.append(a1)
            assert not pure,pure
            out.append(raw1)
        else:out.append(err(pure))
    for a1 in out:
        for h1 in a1:assert all(min(m[:10])>=0 and min(m[11:])>=0 for m in h1)
    print('size',sum(len(k) for a1 in out for k in a1),[len(k) for k in lowed])
    return out
fs=[factor(rr) for rr in args]
alpha0=(g+1)*(4*g+3)**2
alpha1=4*(g+1)*(5*g+3)
alpha2=4*g+3
rr=comb([zero]*9,list(zip([alpha0,alpha1,alpha2],[q,r,t])))
print('final',pretty(rr))
assert not any(rr[:3]+rr[5:])

