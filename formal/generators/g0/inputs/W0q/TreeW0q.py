"""Render the ten arithmetic trees. Compatibility with the original terms is proved in Lean."""
from pathlib import Path
import sys, json
from functools import cache
from collections import Counter
base=Path(__file__).resolve().parent
old=json.loads((base/'../W0n/DataW0n.json').read_text())
nodes=[]
@cache
def new(op,*args):
    t=len(nodes);nodes.append([op,*args]);return t
def atom(i):return new('atom',i)
def lit(i):return new('lit',i)
def neg(x):return new('neg',x)
def mul(x,y):return new('mul',x,y)
def div(x,y):return new('div',x,y)
def add(x,y):return new('add',x,y)
def sub(x,y):return new('sub',x,y)
def power(x,n):return new('pow',x,n)
z=lit(0)
def plus(x,y):return y if x==z else x if y==z else add(x,y)
def times(x,y):return z if x==z or y==z else mul(x,y)
def minus(x,y):return x if y==z else sub(x,y)
def quotient(x,y):return z if x==z else div(x,y)
def negative(x):return z if x==z else neg(x)
k,a,b,lam,w,X,tau=map(atom,[0,2,3,4,41,42,52])
Wdot=sub(add(sub(neg(power(w,2)),mul(a,b)),div(mul(a,sub(lam,mul(lit(2),tau))),power(k,2))),div(power(a,2),power(k,4)))
@cache
def diff(i):
    op,x,*ys=nodes[i]
    if op=='atom':
        if x==0:return mul(k,X)
        if x==41:return Wdot
        if 42<=x<=50 or 52<=x<=60:return atom(x+1)
        assert 2<=x<=16 or 29<=x<=33 or 36<=x<=40,x
        return z
    if op=='lit':return z
    dx=diff(x)
    if op=='neg':return negative(dx)
    y,=ys
    if op=='pow':
        if y==0:return z
        return times(mul(lit(y),power(x,y-1)),dx)
    dy=diff(y)
    if op=='add':return plus(dx,dy)
    if op=='sub':return minus(dx,dy)
    if op=='mul':return plus(times(dx,y),times(x,dy))
    if op=='div':return quotient(minus(dx,times(i,dy)),y)
    assert False
@cache
def clean(i):
    op,x,*ys=old[i]
    if op=='atom':
        if x==1:return div(w,a)
        assert 0<=x<=16 or 29<=x<=33 or 36<=x<=40
        return atom(x)
    if op=='lit':return lit(x)
    if op=='der':return diff(clean(x))
    if op=='pow':return power(clean(x),ys[0])
    return new(op,clean(x),*map(clean,ys))
roots={}
for label,i,last in [('F2',2676,0),('R',376,3),('Y',1227,2),('X',1117,1)]:
    n=clean(i)
    for d in range(last+1):
        if d:n=diff(n)
        title=label+str(d) if label!='F2' else label
        roots[title]=n
def visit(t,seen):
    if t in seen:return
    seen.add(t)
    op,*rest=nodes[t]
    if op in ('atom','lit'):return
    for j in rest[:1 if op=='pow' else 2]:visit(j,seen)
live=set()
for k0,v0 in roots.items():visit(v0,live)
order={j:i for i,j in enumerate(sorted(live))}
def remap(op,*args):
    if op in ('lit','atom'):return [op,*args]
    if op=='pow':return [op,order[args[0]],args[1]]
    return [op,*map(order.get,args)]
final=[remap(*nodes[i]) for i in sorted(live)]
out={k:order[v] for k,v in roots.items()}
def leaf(op,*args):
    words=[str(v) if op in ('lit','atom') or (op=='pow' and i==1) else f'b{v}' for i,v in enumerate(args)]
    return '.'+op+' '+' '.join(words)
def save(path,data):
    p=base/path
    if '--check' in sys.argv:assert p.read_text()==data
    else:p.write_text(data)
    print(path,len(data))
if __name__=='__main__':
    print('arithmetic',len(final),Counter(t[0] for t in final),out)
    print('slots',sorted(t[1] for t in final if t[0]=='atom'))
    save('DataW0q.json',json.dumps({'roots':out,'nodes':final},separators=(',',':'))+'\n')
    lines=['import ReadW0q','noncomputable section','namespace QSR.Integration.Ord.AxisField.Lower','namespace TreeW0q']
    lines.extend(f'noncomputable def b{i} : Term55 := {leaf(*t)}' for i,t in enumerate(final))
    lines.append('end TreeW0q')
    lines.extend(f'noncomputable def out{label}W0q : Term55 := TreeW0q.b{n}' for label,n in out.items())
    lines.append('end QSR.Integration.Ord.AxisField.Lower\n')
    save('NodesW0q.lean','\n'.join(lines))
