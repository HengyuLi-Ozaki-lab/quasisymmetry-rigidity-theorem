"""Separate nine actual field rows from their new multipliers. Use no W1w block values."""
from plan import blocks
from pathlib import Path
import sys
ws=Path('../W1w/join.py').read_text()
exec(ws[ws.index("src=Path('../W1u/generate.py')"):ws.index('hdr=E.hdr')])
exec(ws[ws.index('def balanced(xs):'):ws.index("x=balanced([f'mW")])
hdr="""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000
"""
end='end QSR.Integration.Ord.AxisField.Lower.PackT\n'
out='import StagedU\nimport Plan2o\n'+hdr
for i,b in enumerate(blocks):
    out+=f'noncomputable def vP2p{i} : Data := '+literal(b)+'\n'
out+="""
theorem pair2p (a b : Plan2o) :
    compute2o equations2o (.join a b) =
    (compute2o equations2o a).plus (compute2o equations2o b) := rfl

theorem unit2p (i : ℕ) (m : Term55) :
    compute2o equations2o (.leaf i m) =
    block2o (runCode m) (runCode (equations2o i)) := rfl
"""
output('Values2p',out+end)
x=balanced([f'vP2p{i}' for i in range(9)])
out='import Values2p\n'+hdr+f"""
theorem total2p : zeroCheck (Data.plus {x} (runCode rhs2o).neg) = true := by
  decide +kernel

theorem assemble2p
"""
for i in range(9):out+=f'    (h{i} : compute2o equations2o plan2o_{i} = vP2p{i})\n'
out+="""    : inspectPlan2o equations2o total2o rhs2o = true := by
  unfold inspectPlan2o total2o
  simp only [pair2p,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  exact total2p
"""
output('Combine2p',out+end)
for i,(mod,val,proof) in enumerate([
    ('Cells68V','CellsV.snap12912','CellsV.valueF2V'),
    ('Cells8V','CellsV.snap13215','CellsV.valueR3V'),
    ('Rows1U','dU2','rootR2U'),('Rows0U','dU1','rootR1U'),('Rows0U','dU0','rootR0U'),
    ('Cells48V','CellsV.snap13721','CellsV.valueX1V'),
    ('Cells3V','CellsV.snap13276','CellsV.valueY0V'),
    ('Cells12V','CellsV.snap13393','CellsV.valueY1V'),
    ('Cells37V','CellsV.snap13582','CellsV.valueY2V')]):
    out='import Values2p\nimport '+mod+'\n'+hdr+f"""
theorem block_{i}_2p : compute2o equations2o plan2o_{i} = vP2p{i} := by
  have q : runCode (equations2o {i}) = {val} := {proof}
  unfold plan2o_{i}
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
"""
    output(f'Block{i}P2p',out+end)
out='import Combine2p\nimport Bridge2o\n'+''.join(f'import Block{i}P2p\n' for i in range(9))
src=Path('../W2o/Bridge2o.lean').read_text()
out+=src[src.index('noncomputable section'):src.index('theorem equations2o_zero')]
out+='theorem nine2p : inspectPlan2o equations2o total2o rhs2o = true :=\n  assemble2p '+' '.join(f'block_{i}_2p' for i in range(9))+'\n\n'
out+=src[src.index('theorem bridge2o'):src.index('  have b := result2o')].replace('bridge2o','bridge2p').replace('    (check : inspectPlan2o equations2o total2o rhs2o = true) :','    :')
out+='  exact bridge2o h r rows co g ik mw mu f nine2p\n\nend PackT\nend QSR.Integration.Ord.AxisField.Lower\n'
output('Nine2p',out)

