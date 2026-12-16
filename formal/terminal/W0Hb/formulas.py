"""Normalize the common-end constraints and determine the triangular pivots."""
from pathlib import Path
import sympy as S
M,U,X,T,H,L,R,F0,F2,A0,A2,N,J=S.symbols("M U X T H L R F0 F2 A0 A2 N J")
known=Path('../W0au/Defs0au.lean').read_text()
src=Path('../W0Tp/DefsTP.lean').read_text()
def rhs(s,fn):
 return s.split('noncomputable def '+fn+' ')[1].split(':=',1)[1].strip().split('\n')[0]
def get(k,c):
 raw=rhs(src,'poly'+c+str(k))
 vals={'a':M,'b':1,'l':L,'K0':H,'r':M*R,'m0':A0,'m2':M*A2,'f2':M*F2,'n':N,'t':J}
 f=S.sympify(raw,locals=vals)
 return S.expand(f/{'H':M**2,'G':M,'F':1}[c])
def expected(k,c):
 return S.expand(S.sympify(rhs(known,'ab'[k]+c),locals={'M':M,'H':H,'L':L}))
p2=-16*H+12*R**2-12*L*R-6*(X+8)*R+3*L**2+(3*X+16)*L-48*F0+128*A0+3*X**2/2+16*X-40+48*F2-160*A2
nf2=H/8+X**2/18-5*X/36+X*T/4-S.Rational(76,9)+L/8-5*T/2+4*A2
nf0=-5*H/24+X**2/24+X/3+X*T/6+8*A0/3-S.Rational(13,3)-L/24-3*T/2+2*A2/3
na0=H/2-7*X**2/384-11*X/96-5*X*T/32+S.Rational(275,96)-L/2+15*T/8-A2
nn=(-4*H*T+5*H*L-120*U+8*T**2-12*T*L-3*L**2+6*T*(X-12)*M+(3*X**2-46*X+84)*M)/2
def solve(k):
 c=[(F2,nf2),(F0,nf0),(A0,na0),(N,nn),(R,(X-11)/3+L/2),(X,expected(k,'X'))]
 p=[-S.Rational(320,27),-S.Rational(3842240,339889)][k]
 es=[]
 for f,x in [(p2-p,T),(get(k,'H'),J),(get(k,'F'),M),(get(k,'G'),U)]:
  y=S.expand(f.subs(c))
  g=S.factor(y.coeff(x))
  assert g.is_number
  z=S.expand(x-y/g)
  assert x not in z.free_symbols
  if x!=M:c.append((x,z))
  if x in (T,M,U):assert S.expand(z-expected(k,str(x)))==0,(k,x,z,expected(k,str(x)))
  es.append((g,z))
 return es
if __name__=='__main__':
 for k in range(2):
  for c in 'HGF':print(k,c,get(k,c))
  print(solve(k))
