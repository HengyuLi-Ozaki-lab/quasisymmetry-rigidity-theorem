"""Prepare ten explicit Data and regenerate the independently checkable assembly."""
from pathlib import Path
import sys
sys.path.insert(0,'../W1t')
exec(Path('../W1t/smoke.py').read_text())
src=Path('../W1u/generate.py').read_text()
exec('def literal(i):'+src.split('def literal(i):')[1].split('for part,js')[0].replace('evaluateU(i)','i'))
def output(name,code):
    p=Path(name+'.lean')
    if '--write' in sys.argv and not p.exists():p.write_text(code)
    assert p.read_text()==code
    print(p,len(code))
hdr=E.hdr.replace('1600000000','48000000').replace('250000','200000')
out='import StagedU\n'+hdr
for i,b in enumerate(blocks):
    print(i, max(abs(z).bit_length() for z in b[-1].values()),'bits')
    out+=f'noncomputable def mW{i} : Data := '+literal(b)+'\n'
out+="""
theorem pairW (a b : Plan) :
    compute equationsT1 (.join a b) =
      (compute equationsT1 a).plus (compute equationsT1 b) := rfl

theorem unitW (i : ℕ) (m : Term55) :
    compute equationsT1 (.leaf i m) =
      block (runCode m) (runCode (equationsT1 i)) := rfl
"""
output('ValuesW',out+E.foot)
def balanced(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return '(Data.plus '+balanced(xs[:k])+' '+balanced(xs[k:])+')'
x=balanced([f'mW{i}' for i in range(10)])
out='import ValuesW\n'+hdr
out+=f"""
theorem totalW : zeroCheck (Data.plus {x} (runCode rhsT1).neg) = true := by
  decide +kernel

theorem assembleW
"""
for i in range(10):out+=f'    (h{i} : compute equationsT1 planT1_{i} = mW{i})\n'
out+="""    : inspectPlan equationsT1 totalT1 rhsT1 = true := by
  unfold inspectPlan totalT1
  simp only [pairW,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  exact totalW
"""
output('CombineW',out+E.foot)
for j,mod,val,proof in [
        (4,'Rows0U','dU0','rootR0U'),(3,'Rows0U','dU1','rootR1U'),
        (2,'Rows1U','dU2','rootR2U'),(6,'Cells3V','CellsV.snap13276','CellsV.valueY0V'),
        (1,'Cells8V','CellsV.snap13215','CellsV.valueR3V')]:
    out='import ValuesW\nimport '+mod+'\n'+hdr+f"""
theorem blockW{j} : compute equationsT1 planT1_{j} = mW{j} := by
  have q : runCode (equationsT1 {j}) = {val} := {proof}
  unfold planT1_{j}
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
"""
    if str(j) in sys.argv:output('BlockW'+str(j),out+E.foot)

