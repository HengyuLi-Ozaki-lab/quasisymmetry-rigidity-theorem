"""A 23-dimensional elimination from the four terminal polynomials.
Only integer arithmetic, fractions and elementary row operations are used.
This script checks both the ab initio reduction of the stored tables and
the finite-dimensional certificate in the manuscript. The additional
slow.py check derives the inputs straight from the three position rows.
"""
import csv
from fractions import Fraction
from functools import reduce
from itertools import product
from math import gcd,lcm
from pathlib import Path

if not __debug__:raise RuntimeError("enable assertions")
tables=Path(__file__).resolve().parents[1]/"tables"
axes=[(1,0,0),(0,1,0),(0,0,1)]
def order(e):return sum(e),-e[2],-e[1]
def read(i,name="rows"):
    ret={k:{} for k in 'ABCD'}
    with (tables/f"{name}{i}.csv").open() as f:
        it=csv.reader(f)
        assert next(it)==['polynomial','H','Y','J','coefficient']
        for k,*line in it:
            h,y,j,v=map(int,line)
            assert min(h,y,j)>=0 and v and (h,y,j) not in ret[k]
            ret[k][h,y,j]=v
    return list(ret.values())

def primitive(f):
    if not f:return {}
    d=reduce(gcd,f.values(),0)
    return {m:v//d for m,v in f.items()} if d>1 else f

def normalize(f):
    if not f:return {}
    n=lcm(*(v.denominator for v in f.values()))
    if f[max(f,key=order)]<0:n=-n
    return primitive({m:int(c*n) for m,c in f.items()})

def multiply(f,m):
    return {tuple(a+b for a,b in zip(e,m)):v for e,v in f.items()}

def insert(B,r,order=order):
    """Add one consequence by cancelling established pivots over the integers."""
    while r:
        e=max(r,key=order)
        if e not in B:
            B[e]=primitive(r)
            return e
        t=B[e]
        d=gcd(r[e],t[e])
        a,b=t[e]//d,r[e]//d
        if a!=1:r={m:v*a for m,v in r.items()}
        for m,v in t.items():
            z=r.get(m,0)-b*v
            if z:r[m]=z
            else:r.pop(m,None)
        r=primitive(r)
    return None

def closure(rows):
    """Span through degree 7. At each round grow all rows of degree < 7."""
    B={}
    ranks=[]
    fresh=set()
    for f in rows:
        e=insert(B,dict(f))
        assert e is not None and sum(e)<=7
        fresh.add(e)
    while fresh:
        ranks.append(len(B))
        added=set()
        for e in sorted(fresh,key=order,reverse=True):
            if sum(e)>=7:continue
            for axis in axes:
                t=insert(B,multiply(B[e],axis))
                if t is not None:added.add(t)
        fresh=added
    mins=[e for e in sorted(B,key=order) if all(tuple(a-b for a,b in zip(e,m)) not in B for m in axes)]
    return {e:B[e] for e in mins},ranks

def remainder(rules,f,p=0):
    """Deterministic division by the first usable leading monomial."""
    if p:
        pool={e:v%p for e,v in f.items() if v%p}
    else:pool={e:Fraction(v) for e,v in f.items() if v}
    out={}
    while pool:
        m=max(pool,key=order)
        for e,g in rules.items():
            if any(i<j for i,j in zip(m,e)):continue
            a=pool[m]*pow(g[e],-1,p)%p if p else pool[m]/g[e]
            off=tuple(i-j for i,j in zip(m,e))
            for w,t in multiply(g,off).items():
                v=pool.get(w,0)-a*t
                if p:v%=p
                if v:pool[w]=v
                else:pool.pop(w,None)
            break
        else:out[m]=pool.pop(m)
    return out

def compress(rows):
    a,b,c,d=rows
    # Retain the published signs of A,B for clear comparison.
    ab,ranks=closure([a,b])
    assert ranks==[2,8,20,39,66,81]
    assert list(ab)==[(1,1,0),(0,3,0),(0,2,2),(2,0,3)]
    c0=normalize(remainder(ab,c))
    abc,ranks=closure([a,b,c0])
    assert ranks==[3,12,30,49,76,90,95,96,97]
    assert list(abc)==[(1,1,0),(0,3,0),(0,2,2),*((i,0,5-i) for i in range(1,6)),(0,0,6),(0,1,5)]
    d0=normalize(remainder(abc,d))
    return [a,b,c0,d0],abc

def det(matrix,p):
    d=1
    for i in range(len(matrix)):
        for j in range(i,len(matrix)):
            if matrix[j][i]%p:
                if i!=j:
                    matrix[i],matrix[j]=matrix[j],matrix[i]
                    d=-d
                break
        else:return 0
        d=d*matrix[i][i]%p
        for j in range(i+1,len(matrix)):
            a=matrix[j][i]*pow(matrix[i][i],-1,p)%p
            matrix[j]=[(v-a*w)%p for v,w in zip(matrix[j],matrix[i])]
    return d

def check(label,compact,rules):
    assert [len(f) for f in compact]==[8,11,23,23]
    assert [max(map(sum,f)) for f in compact]==[2,3,5,5]
    p=43
    heads=[g[e]%p for e,g in rules.items()]
    assert all(heads)
    mon=sorted([t for t in product(range(6),range(3),range(6))
                if not any(all(x>=y for x,y in zip(t,m)) for m in rules)],key=order)
    assert len(mon)==23 and not any(sum(m)>5 for m in mon)
    assert [sum(sum(m)==d for m in mon) for d in range(6)]==[1,3,5,6,6,2]
    matrix=[]
    for m in mon:
        s=remainder(rules,multiply(compact[3],m),p)
        assert set(s)<=set(mon)
        matrix.append([s.get(v,0) for v in mon])
    determinant=det(matrix,p)
    assert determinant==[2,12][label]
    print(f"label {label}: leading coefficients mod 43",heads)
    print("remaining monomials by degree: 1 3 5 6 6 2")
    print("PASS size 23, determinant mod 43 =",determinant)

def write_table(i,compact):
    with (tables/f'compact{i}.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['polynomial','H','Y','J','coefficient'])
        for name,row in zip('ABCD',compact):
            for m in sorted(row):out.writerow([name,*m,row[m]])

if __name__=='__main__':
    import sys
    for i in range(2):
        compact,rules=compress(read(i))
        if '--emit' in sys.argv:write_table(i,compact)
        assert compact==read(i,'compact')
        check(i,compact,rules)
