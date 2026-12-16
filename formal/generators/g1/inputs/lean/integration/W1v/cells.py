"""Emit selected blocks only. SHA, estimates and generator are outside the proof."""
from pathlib import Path
import sys, json
# Use the same untrusted Data encoder as W1u.
exec(Path('../W1u/generate.py').read_text().split('for part,js in enumerate')[0])
from collections import defaultdict
wanted={k:v for k,v in d['roots'].items() if k not in ('R0','R1','R2')}
ops=d['nodes']
def deps(i):
    op,*xs=ops[i]
    return [] if op in ('lit','atom') else xs[:1] if op=='pow' else xs
parents=defaultdict(set)
live=set()
def visit(i):
    if i in live:return
    live.add(i)
    for j in deps(i):
        parents[j].add(i)
        visit(j)
K=[]
ends=set()
for name in ['Y0','R3','Y1','X0','Y2','X1','F2']:
    old=live.copy()
    visit(wanted[name])
    K+=sorted(live-old)
    assert K[-1]==wanted[name]
    ends.add(len(K)-1)
order={i:n for n,i in enumerate(K)}
last={i:(len(ops) if i in wanted.values() else max(order[j] for j in parents[i])) for i in live}
cost={}
shape={}
for k in K:
    a=sum(calls.values())
    data=evaluateU(k)
    cost[k]=sum(calls.values())-a
    shape[k]=len(data[3])
    for j in deps(k):
        if last[j]==order[k]:g[j]=None
# Bound scanner cost and favor cuts after a cancellation.
batches=[];which={};start=0
while start<len(K):
    n=0;choices=[]
    for pos in range(start,len(K)):
        i=K[pos];n+=cost[i]
        if n<85000 and pos not in ends:continue
        load=sum(shape[j] for j in K[start:pos+1] if last[j]>pos and deps(j))
        choices.append((n,load,pos))
        if n>=190000 or pos in ends:break
    # Limit the first test and avoid needlessly large payloads.
    best=min(choices,key=lambda x:(x[1]+abs(x[0]-(105000 if not batches else 150000))*.12))
    if choices[-1][2] in ends:best=choices[-1]
    end=best[2]
    ids=K[start:end+1]
    boundary=[i for i in ids if last[i]>end and deps(i)]
    for i in ids:which[i]=len(batches)
    batches.append((ids,boundary,best[0],best[1]))
    start=end+1
print('total blocks',len(batches),'cost',sum(x[2] for x in batches),'payload',sum(x[3] for x in batches),'roots',wanted)
for k,(ids,ex,n,L) in enumerate(batches):
    print('block',k,ids[0],ids[-1],len(ids),len(ex),n,L)
def flat(keys):
    if len(keys)==1:
        j=keys[0]
        return f'(matchesU v{j}.data snap{j})',{j:''}
    mid=len(keys)//2
    l,lf=flat(keys[:mid]);r,rf=flat(keys[mid:])
    return f'({l} && {r})',{j:('1' if j in lf else '2')+q for j,q in {**lf,**rf}.items()}
def emit(b):
    ids,ex,_,L=batches[b]
    mod='Cells'+str(b)+'V'
    imp='Cells'+str(b-1)+'V' if b else 'StagedU'
    def ref(j):
        return ('z' if which[j]<b and deps(j) else 'v')+str(j)
    out=['import '+imp,"""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 45000000
set_option maxRecDepth 200000
namespace CellsV
"""]
    for i in ids:
        op,*a=ops[i]
        args=' '.join(str(n) if op in ('lit','atom') or (op=='pow' and j==1) else ref(n) for j,n in enumerate(a))
        out.append(f'noncomputable def v{i} : Staged := .{op} {args}')
    for i in ex:out.append(f'noncomputable def snap{i} : Data := '+literal(i))
    tree,paths=flat(ex)
    out.append(f'theorem ok{b}V : {tree} = true := by decide +kernel')
    for j,path in paths.items():
        proof=f'ok{b}V'
        for side in path:proof=f'(Bool.and_eq_true_iff.mp {proof}).{side}'
        out.append(f'noncomputable def z{j} : Staged := v{j}.storeChecked snap{j} {proof}')
    for label,i in wanted.items():
        if i in ex:out.append(f'theorem value{label}V : runCode out{label}W0q=snap{i} := Staged.close z{i} out{label}W0q (by decide +kernel)')
    out+=['end CellsV','end QSR.Integration.Ord.AxisField.Lower.PackT','']
    path=Path(mod+'.lean')
    source='\n'.join(out)
    if '--write' in sys.argv:path.write_text(source)
    assert path.read_text()==source
    print(path,len(source))
for a in sys.argv[1:]:
    if a.isdigit():emit(int(a))

