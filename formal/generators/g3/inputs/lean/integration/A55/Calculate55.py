"""Mirror the untrusted candidate ordering. Only the Lean checker proves identities."""
from pathlib import Path
from math import lcm
import json,sys
from collections import Counter
from hashlib import sha256
here=Path(__file__).resolve().parent
B=65536
A=1+B*B
calls=Counter()
def lit(n):return 0,0,1,({0:n} if n else {})
def atom(n):return 1,0,1,{B**n:1}
def neg(a):return (*a[:3],{i:-u for i,u in a[3].items()})
def plus(a,b):
    d=max(a[1],b[1]);s=lcm(a[2],b[2])
    n=max(c[0]+2*(d-c[1]) for c in (a,b))
    p={}
    for c in (a,b):
        off=(d-c[1])*A
        for i,x in c[3].items():
            j=i+off
            p[j]=p.get(j,0)+x*(s//c[2])
    calls['add']+=len(a[3])+len(b[3])
    return n,d,s,{i:u for i,u in p.items() if u}
def mul(a,b):
    p={}
    for i,x in a[3].items():
        for j,y in b[3].items():
            p[i+j]=p.get(i+j,0)+x*y
    calls['mul']+=len(a[3])*len(b[3])
    return a[0]+b[0],a[1]+b[1],a[2]*b[2],{i:u for i,u in p.items() if u}
def inv(a):
    (i,u),=a[3].items()
    m,n=i%B,i//B**2
    t=max(m,n)
    b=2*(a[1]+t)
    assert u>0 and i==m+n*B**2 and a[0]+b<B
    return b,t,u,{(a[1]+t)*A-i:a[2]}
def evalnode(data,g):
    op,*idx=data
    if op=='atom':return atom(idx[0])
    if op=='lit':return lit(idx[0])
    a=g[idx[0]]
    if op=='neg':return neg(a)
    if op=='inv':return inv(a)
    if op=='pow':
        r=lit(1)
        for _ in range(idx[1]):r=mul(a,r)
        return r
    b=g[idx[1]]
    if op=='mul':return mul(a,b)
    if op=='div':return mul(a,inv(b))
    if op=='add':return plus(a,b)
    if op=='sub':return plus(a,neg(b))
    raise ValueError(data)
def evaluate(name):
    data=(here/(name+'Data.json')).read_bytes()
    dag=json.loads(data)
    calls.clear()
    g=[]
    for i,node in enumerate(dag):
        try:r=evalnode(node,g)
        except Exception:
            print('bad',name,i,node,g[node[-1]])
            raise
        assert r[0]<B
        g.append(r)
    print(name,len(dag),sha256(data).hexdigest(),'terms',sum(len(c[-1]) for c in g),'cost',calls)
    print('peak',max(len(c[-1]) for c in g),'bound',max(c[0] for c in g),'denom',max(c[2] for c in g))
    print('final',g[-1][:3],len(g[-1][3]))
    return dag,g
if __name__=='__main__':
    a=evaluate('Diff')[1][-1]
    b=evaluate('Right')[1][-1]
    r=plus(a,neg(b))
    print('difference',r[:3],len(r[3]))
    assert not r[3]

