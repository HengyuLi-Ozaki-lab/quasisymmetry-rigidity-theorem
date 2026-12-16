from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'A71'))
from Support71 import *
def sub(x,y):return plus(x,neg(y))
k,j,aa,bb=map(atom,range(4))
W=mul(aa,j)
x=mul(atom(17),inv(k))
dx=sub(mul(atom(18),inv(k)),mul(x,x))
def coeff(f,i,n=1):
    b,d,s,p=f
    return b,d,s,{m-n*B**i:v for m,v in p.items() if m//B**i%B==n}
def strip(f,g,i):
    v=coeff(g,i)
    j=max(m//B**i%B for m in f[3])
    assert max(m//B**i%B for m in g[3])==1
    t=atom(i)
    quot=lit(0)
    for n in range(j,0,-1):
        y=prod(coeff(f,i,n),*([t]*(n-1)))
        f=sub(mul(f,v),mul(g,y))
        quot=plus(mul(quot,v),y)
    return f,quot,j
def show(name,f,full=False):
    stats=Counter(grade(m,f) for m in f[3])
    J=max(j for _,j in stats)
    I=max(i for i,j in stats if j==J)
    print(name,len(f[3]),I,J,max(i+2*j for i,j in stats),stats[I,J])
    if full:print(S.factor(face(f,I,J)))
def trim(f,b):
    return (*f[:3],{m:c for m,c in f[3].items() if (lambda i,j:i+2*j>=b)(*grade(m,f))})
p,h,g=inputs()
dp=der(p)
u=coeff(p,25)
assert not sub(u,coeff(dp,26))[3]
def reduce(f,s):
    f,q0,n=strip(f,dp,26)
    f,q1,m=strip(f,p,25)
    print(s,n,m,'coeffs',len(q0[3]),len(q1[3]))
    return f

def analyze(name,f,terms=False):
    keys=Counter(grade(m,f) for m in f[3])
    print(name,len(f[3]), "bounds", max(i for i,j in keys), max(i+2*j for i,j in keys))
    selected=[(i,j) for (i,j) in keys if any(i*n+j*q==max(b*n+c*q for b,c in keys) for q,n in [(0,1),(1,2),(1,1),(4,3),(3,2),(2,1)])]
    print('selected',[(i,j,keys[i,j]) for i,j in sorted(selected,reverse=True)])
    if terms:
        for i,j in sorted(selected,reverse=True):
            if keys[i,j]<=250:print(i,j,face(f,i,j))
if __name__=='__main__':
    analyze("pivot",u,True)
    hh=reduce(h,'h')
    gg=reduce(g,'g')
    analyze("HH",hh,True)
    analyze("GG",gg,True)

