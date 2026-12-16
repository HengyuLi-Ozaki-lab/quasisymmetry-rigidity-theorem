from pathlib import Path
import sys
def convert(w):
    u=0
    for j in range(304):
        t=w%2**22
        w//=2**22
        u+=t<<(24*j)
    assert w==0
    return u
def expr(arr,i,j):
    if i+1==j:return str(arr[i])
    mid=(i+j)//2
    return f'(if i.val < {mid} then '+expr(arr,i,mid)+' else '+expr(arr,mid,j)+')'
data=Path('../W2e/inverse22.txt').read_text().splitlines()
assert len(data)==304
B,K=zip(*[[convert(int(a)) for a in line.split()] for line in data])
def output(name,txt):
    f=Path(name+'2f.lean')
    if '--check' in sys.argv:assert f.read_text()==txt
    else:f.write_text(txt)
    print(name,len(txt))
head="""import Common2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

"""
txt=head
for n,v in [('inv',B),('carry',K)]:
    txt+='noncomputable def '+n+'2f (i : Fin 304) : ℕ :=\n  '+expr(v,0,304)+'\n\n'
txt+="""
noncomputable def val2f (m : MonW2e) : ℕ :=
  if m = (13,0,0,0) ∨ m = (12,0,1,0) ∨ m = (0,13,0,0) ∨ m = (0,12,1,0) then 0
  else inv2f (indexW2e m.2.1 m.2.2.1 m.2.2.2)

end QSR.Integration.Ord.AxisField.Lower
"""
output('Data',txt)

