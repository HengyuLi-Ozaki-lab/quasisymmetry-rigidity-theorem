"""Each half and the recombined output are judged by the kernel."""
from pathlib import Path
exec(Path('../A55/Calculate55.py').read_text().split('def evaluate(name):')[0])
d=json.load(open('../W0q/DataW0q.json'))
g=[None]*len(d['nodes'])
def evaluateU(i):
    if g[i] is not None:return g[i]
    t=d['nodes'][i];op,*a=t
    if op not in ('lit','atom'):
        for j in (a[:1] if op=='pow' else a):evaluateU(j)
    g[i]=evalnode(t,g)
    return g[i]
def literal(i):
    b,den,s,p=evaluateU(i)
    assert b<65536
    r='.nil'
    pairs=sorted(p.items())
    for x in reversed(range(0,len(p),12)):
        w=pairs[x:x+12]
        z=0
        for j,c in reversed(w):
            assert 0<=j<2**992 and -(2**95)<=c<2**95
            z=(z<<1088)+j+((c+2**95)<<992)
        r=f'(unpackU {len(w)} {hex(z)} '+r+')'
    return f'⟨true,{b},{den},{s},'+r+'⟩'
for part,js in enumerate(([0,1],[2],[3])):
    hdr='import '+('StagedU' if part==0 else 'Rows'+str(part-1)+'U')+'\n'
    out=hdr+"""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 45000000
set_option maxRecDepth 200000
open TreeW0q
"""
    check=[]
    for j in js:
        root=d['roots'][f'R{j}']
        op,a,b=d['nodes'][root];assert op=='add'
        for name,n in [('l',a),('r',b),('d',root)]:
            out+=f'noncomputable def {name}U{j} : Data := '+literal(n)+'\n'
            if name!='d':check.append(f'matchesU (runCode b{n}) {name}U{j}')
    out+=f'\nprivate theorem batch{part}U : (\n  '+ ' &&\n  '.join(check)+') = true := by decide +kernel\n'
    for k,j in enumerate(js):
        root=d['roots'][f'R{j}'];_,a,b=d['nodes'][root]
        steps='\n  have h := batch'+str(part)+'U\n  simp only [Bool.and_eq_true] at h\n  '
        m=len(check)
        def ref(t):return 'h'+'.1'*(m-t-1)+('.2' if t else '')
        out+=f"""
private theorem assembled{j}U : matchesU (lU{j}.plus rU{j}) dU{j}=true := by decide +kernel

theorem rootR{j}U : runCode outR{j}W0q = dU{j} := by{steps}let l : Staged := ⟨b{a},runCode b{a},rfl⟩
  let r : Staged := ⟨b{b},runCode b{b},rfl⟩
  let s := (l.storeChecked lU{j} {ref(2*k)}).add (r.storeChecked rU{j} {ref(2*k+1)})
  exact (s.storeChecked dU{j} assembled{j}U).valid
"""
    out+="""
end QSR.Integration.Ord.AxisField.Lower.PackT
"""
    f=Path(f'Rows{part}U.lean') if part<2 else Path('pending/Rows2U.lean.in')
    if '--write' in sys.argv:f.write_text(out)
    assert f.read_text()==out
    print(f,len(out),sum(1 for v in g if v),calls)

