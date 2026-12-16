"""Two radical consequences of the unit null observation by integer rows.

Pure standard library. The four columns of exponents stand for g,B,p,V.
Powers are small, and all intermediate rows come from the ideal, products,
and derivatives. No conclusion about a characteristic-zero root is based
on computations over a finite field. null_unit.py checks the input from
the position equations, including every coefficient and velocity.
"""
from functools import lru_cache
from math import gcd
from slow_rank import insert as echelon, primitive
if not __debug__:raise RuntimeError("enable assertions")

axes=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def row(*args):
    ans={}
    for c,w in args:
        e=tuple(w.count(k) for k in 'gBpV')
        assert sum(e)==len(w) and e not in ans and c
        ans[e]=c
    return ans

vel=[row((1,'g'),(1,'gg'),(-1,'gB')),
     row((2,'B'),(1,'gB'),(-1,'pB'),(-1,'BB')),
     row((1,'p'),(-1,'pp'),(1,'V')),
     row((2,'V'),(1,'gV'),(-2,'pV'),(-2,'BV'),(1,'pB'))]
obs=row((-1,'ggV'),(1,'gpp'),(-1,'gpB'),(-1,'gpV'),(-3,'gp'),(3,'gBV'),(3,'gV'),
        (1,'ppp'),(-2,'ppB'),(-3,'pp'),(1,'pBB'),(9,'pB'),(5,'pV'),
        (-2,'BBV'),(-2,'BV'),(-9,'B'),(-2,'VV'),(3,'V'))
def mul(e,f):return tuple(x+y for x,y in zip(e,f))
def raw(e,f):return tuple(x-y for x,y in zip(e,f))
@lru_cache(None)
def weight(e):return sum(e)+e[3]
@lru_cache(None)
def order(e):return weight(e),-e[2],-e[0],-e[1]
def insert(rows,q):return echelon(rows,q,order)

@lru_cache(None)
def D(e):
    r={}
    for i,(m,v) in enumerate(zip(e,vel)):
        if not m:continue
        l=raw(e,axes[i])
        for j,c in v.items():
            w=mul(j,l)
            r[w]=r.get(w,0)+m*c
    return r

def derive(p):
    r={}
    for e,v in p.items():
        for m,a in D(e).items():
            val=r.get(m,0)+v*a
            if val:r[m]=val
            else:r.pop(m,None)
    return r

def clean(rows):
    """Eliminate back through the pivots. This only controls integer growth."""
    for key in sorted(rows,key=order):
        r=rows[key]
        for e in sorted(set(r).intersection(rows)-{key},key=order,reverse=True):
            t=rows[e]
            a,b=t[e],r[e]
            z=gcd(a,b)
            a//=z
            b//=z
            if a!=1:r={m:v*a for m,v in r.items()}
            for m,v in t.items():
                z=r.get(m,0)-b*v
                if z:r[m]=z
                else:r.pop(m,None)
            r=primitive(r)
        assert max(r,key=order)==key
        rows[key]=r

def closure(cap=9):
    rows={}
    fresh=[insert(rows,dict(obs))]
    ranks=[len(rows)]
    while fresh:
        nd=[]
        for e in sorted(fresh,key=order):
            for f in axes+[None]:
                if weight(e)+(weight(f) if f else 1)>cap:continue
                q=derive(rows[e]) if f is None else {mul(m,f):r for m,r in rows[e].items()}
                t=insert(rows,q)
                if t:nd.append(t)
        clean(rows)
        ranks.append(len(rows))
        print('round',len(ranks)-1,'rank',len(rows),flush=True)
        fresh=nd
    return rows,ranks

def cube(f):
    s={}
    for u,x in f.items():
        for v,y in f.items():
            for w,z in f.items():
                e=mul(mul(u,v),w)
                s[e]=s.get(e,0)+x*y*z
    return s

def projected(rows,omit,candidates):
    """Exhibit the whole intersection, including its dimension."""
    ready={}
    order2=lambda m:(sum(m[j]for j in omit),order(m))
    for r in rows.values():
        assert echelon(ready,r,order2) is not None
    dim=sum(order2(e)[0]==0 for e in ready)
    assert dim==len(candidates)
    basis={}
    for q in candidates:
        assert all(order2(e)[0]==0 for e in q)
        assert insert(basis,q) is not None
        assert insert(dict(rows),q) is None
    return dim

if __name__=='__main__':
    R,ranks=closure()
    assert ranks==[1,6,21,55,110,175,229,269,322,338,346,348,348]
    for name,q in [('B^5',row((1,'BBBBB'))),
                   ('(p(g+p)(g+2p))^3',cube(row((1,'ggp'),(3,'gpp'),(2,'ppp'))))]:
        assert insert(dict(R),q) is None
        print('PASS exact membership',name)

    B=[row((1,'B'*i))for i in range(5,10)]
    # p^3 (g+p)^2 (g+2p) times the four cubic monomials
    factor=row((1,'gggppp'),(4,'ggpppp'),(5,'gppppp'),(2,'pppppp'))
    GP=[{mul(e,(i,0,3-i,0)):c for e,c in factor.items()}for i in range(4)]
    print('PASS elimination to B, basis B^5 through B^9, dimension',projected(R,[0,2,3],B))
    print('PASS elimination to g,p, factored cubic multiples, dimension',projected(R,[1,3],GP))
