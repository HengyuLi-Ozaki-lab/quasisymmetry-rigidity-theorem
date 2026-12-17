"""PAPER certificate. Exact rational endpoint arithmetic; no floating sign tests."""
import json
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
import numpy as np

class Interval:
    def __init__(self,a,b=None):
        self.a=Q(a)
        self.b=self.a if b is None else Q(b)
        assert self.a<=self.b
    def __add__(self,t):
        if not isinstance(t,Interval): t=Interval(t)
        return Interval(self.a+t.a,self.b+t.b)
    __radd__=__add__
    def __neg__(self): return Interval(-self.b,-self.a)
    def __sub__(self,t): return self+-t
    def __mul__(self,t):
        if not isinstance(t,Interval): t=Interval(t)
        p=[x*y for x in [self.a,self.b] for y in [t.a,t.b]]
        return Interval(min(p),max(p))
    __rmul__=__mul__
    def sign(self):
        if self.a>0: return 1
        if self.b<0: return -1
        return 0

def det(M):
    a,b,c=M
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))

def enclosure(obj):
    e4=Q(obj['e4'])
    N=10**60
    v=isqrt(isqrt(int(e4*N**4)))
    assert Q(v,N)**4<e4<Q(v+1,N)**4
    e=Interval(Q(v,N),Q(v+1,N))
    def at(c):
        out=Interval(0)
        for coeff in reversed(c): out=out*e+Q(coeff)
        return out
    H=[[at(c) for c in row] for row in obj['rows']]
    return H

def verify(key,obj,graph):
    H=enclosure(obj)
    assert max(abs(float(x.a)-float(y)) for row,other in zip(H,graph['H']) for x,y in zip(row,other))<1e-15
    assert any((H[i][10]*H[j][11]-H[j][10]*H[i][11]).sign() for i in range(3) for j in range(i))
    # Unmeasured B33c,s become two extra free columns. Their image has
    # dimension two; after adding the two drives it has dimension three.
    assert any(det([[row[8],row[9],row[k]] for row in H]).sign() for k in (10,11))
    print(key,'without m=3: exact rank added by axis after eliminating free m=3 = 3 - 2 = 1')
    def matrix(t):
        return [[row[k]-t*row[j] for j,k in enumerate([3,6,7])] for row in H]
    assert det(matrix(Interval(0))).sign()
    assert all(det(matrix(Interval(Q(k,10)**2))).sign() for k in (1,2,3))
    for indices in [(1,2),(1,3),(2,3),(1,2,3)]:
        effective=1/sum(Q(100,i*i) for i in indices)
        assert det(matrix(Interval(effective))).sign()
    print(key,'det nonzero at all four effective values for 2/3 radii and 1/2 tail pairs')
    # Find *candidate* root boxes using the graph. Proof uses only H and exact boxes.
    B=np.array(graph['y'],float)[[3,6,7],:3]
    roots=sorted((-1/np.linalg.eigvals(B)).real)
    prev=None; report=[]
    for u in roots:
        size=10**12
        k=int(np.floor(u*size))
        a,b=Q(k-2,size),Q(k+3,size)
        assert a*b>0 and (prev is None or a>prev)
        prev=b
        assert det(matrix(Interval(a))).sign()*det(matrix(Interval(b))).sign()==-1
        if a>0:
            M=matrix(Interval(a,b))
            drive=[row[10]*3-row[11]*4 for row in H]
            assert any(det([row[:j]+[d]+row[j+1:] for row,d in zip(M,drive)]).sign()
                       for j in range(3))
            report.append(f'[{a*size},{b*size}]/1e12 (r approx {np.sqrt(u):.10f})')
    assert len(roots)==3  # disjoint sign changes exhaust a polynomial of degree <= 3
    print(key,'exact drive rank=2; det nonzero at 0,.01,.04,.09; all positive t=r^2 boxes:',
          ', '.join(report),'; rank with d=3,-4 is 3 at each positive root')

if __name__=='__main__':
    path=Path(__file__).resolve().parent
    data=json.loads((path/'algebra.json').read_text())
    base=json.loads((path/'primitive.json').read_text())
    assert len(data)==6 and data.keys()==base.keys()
    for k in data: verify(k,data[k],base[k])
    print('PASS')
