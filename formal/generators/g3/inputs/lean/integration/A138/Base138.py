import sys,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'A136'))
from Probe136 import *
def subst(q,subs):
    rows=[subs.get(h,h) for h in R.gens]
    ps=[{0:one} for _ in rows]
    def powr(j,n):
        if n not in ps[j]:ps[j][n]=exp(rows[j],n)
        return ps[j][n]
    T=zero
    for m,c in q.items():
        r=one*c
        for j,n in enumerate(m):
            if n:r*=powr(j,n)
        T+=r
    return T
vs=[x,v,u,f,l]
eq=[p0,m0,n0]+[D[t] for t in vs[:3]]
cen0={x:-one/2,v:zero,u:zero,f:zero,l:zero}
def center(q):return subst(q,cen0)
def lead(q):
    return center(coeff(q,0))
def show(q):
    print('row',str(lead(q)),[str(lead(q.diff(t))) for t in vs],flush=True)
    print('z:',len(center(coeff(q,1))),flush=True)
if __name__=='__main__':
    for q in eq:show(q)
    print('s',lead(ss),[str(lead(ss.diff(t))) for t in vs],flush=True)
    print('sz',len(center(coeff(ss,1))),flush=True)
    print('K',len(center(coeff(ds,1))),[str(lead(ds.diff(t))) for t in vs],flush=True)

