"""Publish the elimination polynomials with integer coefficients and the normalized GF solution."""
from slow import *
head="""import FinalTP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUa
set_option maxHeartbeats 180000000
set_option maxRecDepth 120000
variable {F : Type} [_root_.Field F] [CharZero F]
"""
tail="""end QSR.Integration.Ord.AxisField.Lower.SlowUa
"""
def lean(c):
 return str(c).replace('**','^')
def produce():
 src=head
 for i in range(2):
  sub=adapt(i)
  for v,ar in [(X,''),(L,''),(D,' (H J : F)'),(M,' (J : F)'),(N,' (H J : F)')]:
   src+=f'\nnoncomputable def {v}{i}{ar} : F :=\n  {lean(sub[v])}\n'
  f=Path('logs/slow%d.txt'%i).read_text().splitlines()
  assert len(f)==4
  for z,expr in zip('ABCD',f):
   assert S.expand(S.sympify(expr,locals={'H':H,'Y':Y,'J':J})).is_polynomial(H,Y,J)
   src+=f'\nnoncomputable def row{i}{z} (H Y J : F) : F :=\n  {expr.replace("**","^")}\n'
  src+=f'\ndef Rows{i} (H Y J : F) : Prop :=\n  '+' ∧ '.join(f'row{i}{z} H Y J=0' for z in 'ABCD')+'\n'
 src+='\n'+tail
 p=Path('TerminalUa.lean')
 if '--write' in sys.argv and (not p.exists() or p.read_text()!=src):p.write_text(src)
 assert p.read_text()==src
 print(p,len(src))
if __name__=='__main__':produce()
