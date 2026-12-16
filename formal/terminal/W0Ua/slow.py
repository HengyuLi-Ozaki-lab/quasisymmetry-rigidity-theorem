"""Explore the stationary slow end.  b=1 is shorthand for the dimensionless parameters.
The physical identities require the actual field, not a series existence assumption."""
import sympy as S,sys
from pathlib import Path
from functools import lru_cache
sys.path.insert(0,str(Path('../W0Hb').resolve()))
import formulas as cf
from formulas import M,U,X,H,L,R,F0,F2,A0,A2,N,J
names=S.symbols('k S a b l K p q r m0 m1 m2 f0 f1 f2 f3 n '+ ' '.join('L'+str(i) for i in range(17,41))+' w x d e g h j6 j7 j8 j9 j10 t f j o y5 y6 y7 y8 y9 y10')
k,_,a,b,l,K,p,q,r,m0,m1,m2,f0,f1,f2,f3,n=names[:17]
w,x,d,e,g,h=names[41:47]
T=names[52:];I=names[42:52]
om,z,u,v,Y,D,B,A,i0,t0=S.symbols('om z u v Y D B A i0 t0')
Z=S.Symbol('Z'); ts=S.symbols('V0:10');xs=S.symbols('U0:10')
# X=xi, H=bK,L=b lam; D=b(f₂−4m₂)/a, V=bτ; M=ab³, N=b²n₂.
Rvar=(X-4+L)/2
sM=5-3*X/2-L
labels={a:M,b:1,K:H,l:L,p:1+Rvar,q:S.S.Zero,r:M*Rvar,m2:M*A2,m0:(sM+H-L)/2-A2,
 m1:i0,f2:M*(D+4*A2),f3:M*t0,f1:3*i0+t0,
 f0:(7-3*H)/6+D-2*A2+3*(sM+H-L)/2,n:N,w:om*Z,
 **{o:om**(ii+1)*xs[ii] for ii,o in enumerate(I)},**{o:om**ii*ts[ii] for ii,o in enumerate(T)}}
def raw(tag,n):
 file=Path('../W0Ge/logs' if n<=2 else '../W0Gf/logs')/f'{tag}{n}.txt'
 return S.sympify(file.read_text(),locals={str(s):s for s in names})
@lru_cache(None)
def nr(tag,deg):
 weight=2*deg+int(tag=='H')
 expr=0
 for j in range(weight+1):
  for term in S.Add.make_args(raw(tag,j)):
   if sum(term.as_powers_dict()[v] for v in T)+j==weight:expr+=term
 expr=S.expand(expr.xreplace(labels)/{'R':M**2,'J':M**3,'H':M,'G':om*M**3}[tag])
 def trim(e):
  m=e.as_powers_dict()
  i=m[om]
  assert i%2==0, str(e)
  return e.xreplace({om:S.S.One})*(-M)**(i//2)
 eq=S.expand(sum(trim(v) for v in S.Add.make_args(expr)))
 print(tag,deg,len(S.Add.make_args(eq)),sorted(map(str,eq.free_symbols)),flush=True)
 return eq
def ml(a,b):return [S.expand(sum(a[j]*b[i-j] for j in range(i+1))) for i in range(len(a))]
def drift(U,f):
 return ml(U,[-2*i*a for i,a in enumerate(f)])
def vars_(data):
 W0,U0,V0=map(list,zip(*data))
 vs={Z:W0}
 for a0,l0 in [(U0,xs),(V0,ts)]:
  for nn in l0[:6]:vs[nn]=a0;a0=drift(U0,a0)
 return vs
def coeff(tag,vs,deg,pr=True):
 terms=list(vs)
 memo={(0,)*len(terms):[1]+[0]*deg}
 def mon(p):
  if p not in memo:
   n=next(i for i,e in enumerate(p) if e)
   r=list(p);r[n]-=1
   memo[p]=ml(vs[terms[n]],mon(tuple(r)))
  return memo[p]
 f=S.expand(sum(c*mon(p)[deg-i] for i in range(deg+1) for p,c in S.Poly(nr(tag,i),*terms).terms()))
 if pr:print('coeff',tag,deg,S.factor(f),flush=True)
 return f
def prec():
 for i in range(3):
  data=[(1,S.S.Half,Y)]+[(S.Symbol(f'z{n}'),S.Symbol(f'u{n}'),S.Symbol(f'v{n}')) for n in range(1,i)]+([(z,u,v)] if i>0 else [])
  vs=vars_(data)
  for tag in 'RHJ':coeff(tag,vs,i)
def adapt(c):
 xi,Q=[(S.Rational(52,9),-S.Rational(320,27)),(-S.Rational(7796,583),-S.Rational(3842240,339889))][c]
 lam=S.cancel((Q-3*xi**2/2+8*xi-8)/8)
 fixed={X:xi,L:lam}
 sub={A0:(sM+H-L)/2,R:Rvar,A2:0,F2:D}
 gf=[cf.get(c,i).subs(sub,simultaneous=True).subs(fixed) for i in 'HFG']
 sol=S.solve(gf,[D,M,N],dict=True,simplify=False)[0]
 print('GF',c,fixed,sol,flush=True)
 return fixed|sol
if __name__=='__main__':
 prec()
 adapt(0);adapt(1)
