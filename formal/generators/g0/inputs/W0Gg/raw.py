"""Physical Laurent tables for k^(-5), with independent kernel tests on the complete physical rows."""
from pathlib import Path
from functools import lru_cache
from math import gcd
import sys
import sympy as S
head=Path('TruncateGg.lean').read_text().split('noncomputable def coord')[0].split('import FinalGf\n')[1].replace('170000000','870000000').replace('145000','230000')
end='\nend QSR.Integration.Ord.AxisField.Lower.FastGg\n'
def emit(tag,src):
 pth=Path(tag+'.lean')
 if '--write' in sys.argv and (not pth.exists() or pth.read_text()!=src):pth.write_text(src)
 assert pth.read_text()==src
 print(tag,len(src),flush=True)
names=S.symbols('k S a b l K p q r m0 m1 m2 f0 f1 f2 f3 n '+ ' '.join('L'+str(i) for i in range(17,41))+' w x d e g h j6 j7 j8 j9 j10 t f j o y5 y6 y7 y8 y9 y10')
k,_,a,b,l,K,p,q,r,m0,m1,m2,f0,f1,f2,f3,n=names[:17]
w,x,d,e,g,h=names[41:47]
t,f,j,o,y5=names[52:57]
eta=S.Symbol('eta')
T=names[52:57]
L=names[42:47]
vlist=[eta,*names[2:17],w,*L,*T]
exec("def astE"+Path('../W0Ge/genrows.py').read_text().split('def astE')[1].split('eta=S.Symbol')[0])
@lru_cache(None)
def raw(tag,d0):
 file=Path('../W0Ge/logs' if d0<=2 else '../W0Gf/logs')/f'{tag}{d0}.txt'
 return S.sympify(file.read_text(),locals={str(s):s for s in names})
@lru_cache(None)
def raw5(tag):
 fac=12*a*a if tag=='H' else S.S.One
 v=S.expand(fac*sum(eta**j0*raw(tag,j0) for j0 in range(6)))
 assert v.free_symbols<=set(vlist)
 return v
def hor(v,syms):
 out=S.horner(v,*[z for z in syms if v.has(z)],domain='EX')
 assert S.expand(v-out)==0
 return out
def generate():
 for tag,height,code,val in [('R',2,'lowerR','correctLower'),('H',3,'h12','twelve'),('J',2,'SmallAB.sweep','SmallAB.sweep_correct')]:
  exp=raw5(tag)
  poly=hor(exp,[eta,*reversed(T),*reversed(L),w,a])
  row='row5'+tag
  s0='import TruncateGg\n'+head+f"""
noncomputable def {row} : Expr68 := {astE(poly)}

theorem {row}_test : trial {row} {5-height} {code}=true := by decide +kernel

theorem {row}_small (r : Remaining) (rows : FieldRows h r) (g : Time0u.Base h O co w)
    (mt : torque h/k h ∈ O) : Reduces O (k h^5*source h r {row}) 0 :=
  small_reading r g mt {row} {5-height} ({val} r rows) {row}_test
"""
  emit('Raw'+tag+'Gg',s0+end)
if __name__=='__main__':generate()
