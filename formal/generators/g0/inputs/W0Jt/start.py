from pathlib import Path as P
from sys import argv
import sympy as S
import sys,hashlib
sys.set_int_max_str_digits(0)
B,C,t,V=S.symbols('B C t v')
def source(i):
 p=P('../W0Gi/logs/f%d.txt'%i)
 print('using',p,hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
 return S.sympify(p.read_text(),locals={'B':B,'C':C,'t':t})
a=P('../W0Gg/bridge.py').read_text()
b=P('../W0Gg/raw.py').read_text()
exec(a[a.index('def polyexpr'):a.index('def term(')])
exec(b[b.index('def hor('):b.index('def generate(')])
fs={i:source(i) for i in range(2,6)}
def emit(name,imports,body):
 s=''.join('import '+k+'\n' for k in imports.split())
 s+="""
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TenJet
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

"""+body+'\nend QSR.Integration.Ord.AxisField.Lower.TenJet\n'
 p=P(name+'Jt.lean')
 if '--write' in argv and (not p.exists() or p.read_text()!=s): p.write_text(s)
 assert p.read_text()==s
def lit(p,vs):
 return polyexpr(hor(p,vs),[None,None,None,*vs])
def init():
 s='''noncomputable def env {E : Type} [One E] (B C t s : E) (i : ℕ) : E :=
  if i=1 then s else if i=3 then B else if i=4 then C else if i=5 then t else 1

'''
 for i in range(2,6):
  s+=f'noncomputable def f{i} : Expr68 := {lit(fs[i],[B,C,t])}\n\n'
 emit('Rows','FinalGf',s)
if __name__=='__main__':init()
