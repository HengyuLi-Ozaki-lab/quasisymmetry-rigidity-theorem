"""Reconstruct term syntax, including the original association of each input equation."""
import ast,sys
from bez import *
head="""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUa
open PackT Labels0au
set_option maxHeartbeats 780000000
set_option maxRecDepth 240000
set_option synthInstance.maxHeartbeats 450000
"""
tail="""end QSR.Integration.Ord.AxisField.Lower.SlowUa
"""
def plain(x):return f'(.lit {x})' if x>=0 else f'(.neg (.lit {-x}))'
def branch(v):
 if not v:return '(.lit 0)'
 if len(v)==1:return v[0]
 n=len(v)//2
 return f'(.add {branch(v[:n])} {branch(v[n:])})'
def poly(row):
 terms=[]
 for k,t in sorted(row.items()):
  a=plain(t)
  for i,n in enumerate(decode(k),3):
   if n>0:a=f'(.mul {a} (.pow (.atom {i}) {n}))'
  terms.append(a)
 return branch(terms)
def parse(a):
 if isinstance(a,ast.Constant):return plain(a.value)
 if isinstance(a,ast.Name):return '(.atom '+str(3+'HYJ'.index(a.id))+')'
 if isinstance(a,ast.UnaryOp):
  assert isinstance(a.op,ast.USub)
  return '(.neg '+parse(a.operand)+')'
 if isinstance(a.op,ast.Pow):return f'(.pow {parse(a.left)} {a.right.value})'
 tag={ast.Mult:'mul',ast.Add:'add',ast.Sub:'sub'}[type(a.op)]
 return f'(.{tag} {parse(a.left)} {parse(a.right)})'
def save(f,text):
 p=Path(f+'.lean')
 if '--write' in sys.argv and (not p.exists() or p.read_text()!=text):p.write_text(text)
 assert text==p.read_text()
 print(f,len(text),flush=True)
def main(i):
 d,m=ast.literal_eval(Path(f'logs/cert{i}.txt').read_text())
 expr=Path(f'logs/slow{i}.txt').read_text().splitlines()
 labels='ABCD'
 fn=f'Check{i}Ua'
 bits='import BezoutUa\n'+head
 for j,c in enumerate(labels):
  bits+=f'\nnoncomputable def src{i}{c} : Term55 :=\n  {parse(ast.parse(expr[j],mode="eval").body)}\n'
  bits+=f'\nnoncomputable def mult{i}{c} : Term55 :=\n  {poly(m[j])}\n'
 args=' '.join(f'{name}{i}{c}' for name in ['src','mult'] for c in labels)
 bits+=f'''
noncomputable def rhs{i} : ℕ := {d}

theorem bezout{i} : sumCheck {args} rhs{i} = true :=
  by decide +kernel
'''
 save(fn,bits+tail)
 src=f'import {fn}\nimport TerminalUa\n'+head
 src+=f'''variable {{F : Type}} [_root_.Field F] [CharZero F]

theorem exclude{i} {{H Y J : F}} (g : Rows{i} H Y J) : False := by
  obtain ⟨a,b,c,d⟩ := g
  exact collapse H Y J {args} rhs{i} bezout{i} (by decide +kernel)
    a b c d
'''
 save(f'End{i}Ua',src+tail)
for i in (0,1):main(i)
