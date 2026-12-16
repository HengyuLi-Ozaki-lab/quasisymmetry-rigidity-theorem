"""Produce integer cofactor pairs by fraction-free elimination.
Both output cofactors and their resulting scalar are stripped of known
common polynomial factors. No validity of this producer is assumed by
the Lean side, which checks each polynomial identity directly.
"""
from pathlib import Path
from time import perf_counter
from math import gcd
import json, hashlib, sys, sympy
assert __debug__ and sys.argv[1:] in [["--check"], ["--write"]]
from sympy.polys.rings import ring
from sympy import ZZ
p=json.loads(Path("../A3/PinInputs.json").read_text())
def compute(left,right):
    t=perf_counter()
    if left=='A':
        K,h,x=ring('h,x',ZZ)
        get=lambda k:[K.from_dict({(a,b):c for a,b,d,c in p[k] if d==i}) for i in range(1+max(r[2] for r in p[k]))]
    else:
        K,h=ring('h',ZZ)
        get=lambda k:[K.from_dict({(a,):c for a,b,d,c in p[k] if b==i}) for i in range(1+max(r[1] for r in p[k]))]
    f,g=get(left),get(right)
    m,n=len(f)-1,len(g)-1
    N=m+n
    cols=[]
    for poly,count in [(f,n),(g,m)]:
        for i in range(count):
            cols.append([K.zero]*i+poly+[K.zero]*(count-1-i))
    cols.append([K.one]+[K.zero]*(N-1))
    M=list(map(list,zip(*cols)))
    prev=K.one
    for i in range(N-1):
        if M[i][i]==0:
            r=next(j for j in range(i+1,N) if M[j][i])
            M[i],M[r]=M[r],M[i]
        pivot=M[i][i]
        for j in range(i+1,N):
            for k in range(i+1,N+1):
                if M[j][k] or (M[i][k] and M[j][i]):
                    M[j][k]=(pivot*M[j][k]-M[i][k]*M[j][i]).exquo(prev)
        prev=pivot
    D=M[-1][-2]
    c=[K.zero]*N
    for j in range(N-1,-1,-1):
        c[j]=(D*M[j][-1]-sum((M[j][k]*c[k] for k in range(j+1,N)),K.zero)).exquo(M[j][j])
    scale=K(gcd(*(int(u.content()) for u in c+[D])))
    for fac in [h,h-1,h-2]+([x,h+3*x] if left=='A' else []):
        while all(not u%(scale*fac) for u in c+[D]):
            scale=scale*fac
    c=[w.exquo(scale) for w in c]
    d=D.exquo(scale)
    print(left,right,'scaled by',str(scale)[:80],sum(map(len,c)),len(d),'maxbits',max(abs(int(y)).bit_length() for w in c for y in w.values()),'sec',perf_counter()-t,flush=True)
    if left=='A':
        out=[[[a,b,e,int(z)] for e,w in enumerate(j) for (a,b),z in w.items()] for j in [c[:n],c[n:],[d],[scale]]]
    else:
        out=[[[a,e,0,int(z)] for e,w in enumerate(j) for (a,),z in w.items()] for j in [c[:n],c[n:],[d],[scale]]]
    out=[sorted(items) for items in out]
    path=Path("PinBez"+right+".json")
    text=json.dumps(out)
    if sys.argv[1]=="--write":
        path.write_text(text)
    else:
        assert path.read_text()==text
    print(path,hashlib.sha256(text.encode()).hexdigest(),flush=True)
if __name__=='__main__':
    print(sys.version,sympy.__version__)
    for a,b in ('AB','AC','AE','RS','RT'):
        compute(a,b)
