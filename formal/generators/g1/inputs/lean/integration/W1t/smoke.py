"""Untrusted smoke test of every Data field used by the plan, including denominator offsets."""
from fractions import Fraction
from collections import defaultdict
import encode as E
"""Estimate live arithmetic across possible fold boundaries. No mathematical output."""
from pathlib import Path
from collections import Counter
exec(Path('../A55/Calculate55.py').read_text().split('def evaluate(name):')[0])
d=json.load(open('../W0q/DataW0q.json'))
args=[([] if op in ('lit','atom') else a[:1] if op=='pow' else a) for op,*a in d['nodes']]
roots=set(d['roots'].values())
last=[j for j in range(len(args))]
for j,L in enumerate(args):
    for i in L:last[i]=j
for j in roots:last[j]=len(args)

g=[]
for j,t in enumerate(d['nodes']):
    u=evalnode(t,g)
    g.append(u)
    assert u[0]<B
    for i in args[j]:
        if last[i]==j:g[i]=None
def wt(i):
    return 1 if i==0 else i-15 if 17<=i<=22 else i-22 if 23<=i<=28 else 8 if i==34 else 7 if i==35 else i-41 if 42<=i<52 else max(0,i-54)
from functools import lru_cache
@lru_cache(None)
def weight(i):
    return sum(wt(j)*((i>>(16*j))%B) for j in range(62))
def fold(op,t):
    n=len(t)//2
    if n==0:return t[0]
    u=op(fold(op,t[:n]),fold(op,t[n:]))
    assert u[0]<B
    return u
def mono(t):
    z=Fraction(t[0])*288;assert int(z)==z
    a=[lit(int(z))]
    for j,m in t[1:]:
        c=atom(E.slots[E.names[j]])
        p=lit(1)
        for _ in range(abs(m)):p=mul(c,p)
        a.append(p if m>0 else inv(p))
    return fold(mul,a)
def poly(t):return fold(plus,list(map(mono,t)))
terms=0
def block(m,q):
    global terms
    b,d,s,p=q
    t=8+m[1]+d
    n=max(map(weight,m[3]),default=0)
    assert n<=t
    h={i:z for i,z in p.items() if weight(i)>t-n}
    terms+=len(h)*len(m[3])
    return mul(m,(b,d,s,h))
blocks=[]
groups=0
for name,rows in E.d['multipliers'].items():
    c=name.replace('X3_','X').replace('Y3_','Y').replace('_','')
    q=g[d['roots'][c]]
    parts=defaultdict(list)
    for row in rows:parts[E.wt(row)].append(row)
    groups+=len(parts)
    blocks.append(fold(plus,[block(poly(v),q) for _,v in sorted(parts.items())]))
    print(c,len(parts),blocks[-1][:3],len(blocks[-1][3]),flush=True)
val=fold(plus,blocks)
z=plus(val,neg(poly(E.d['head'])))
assert z[0]<B and not z[3]
print('groups',groups,'pairs',terms,'plan',val[:3],len(val[3]),'final',z[:3],len(z[3]),'PASS')

