from pathlib import Path
exec(Path('../W1aa/Face2AA.py').read_text().split('for c,z,n in')[0])
from fractions import Fraction
import sympy as S
names=S.symbols('k S a b l K p q r m0 m1 m2 f0 f1 f2 f3 n '+ ' '.join('L'+str(i) for i in range(17,41))+' w x d e g h j6 j7 j8 j9 j10 t f j o y5 y6 y7 y8 y9 y10')
def coeffs(z,wt=lambda i,j:i==2):
 b,d,s,ps=z
 def take(i):return wt(i%B-d,sum((i>>(j*16))%B for j in range(52,62)))
 def mono(i):
  res=S.Integer(1)
  for j,t in enumerate(names):
   n=(i>>(j*16))%B-d*(j in [0,2])
   if n:res*=t**n
  return res
 return sum(S.Rational(v,s)*mono(i) for i,v in ps.items() if take(i))
def he(z):return S.expand(coeffs(z)/names[0]**2)
def tr(z):return coeffs(z,lambda i,j:i==0 and j==3)
W1=sum1(neg(prod(w,w)),neg(prod(a,b)),prod(a,sum1(atom(4),neg(prod(lit(2),t))),inv(prod(k,k))),neg(prod(a,a,inv(prod(k,k,k,k)))))
H3=sum1(H,neg(prod(lit(3),a,t,R)))
DH=sum1(P['Y1'],prod(lit(2),x,sum1(H,neg(P['Y0']))),
 prod(k,k,inv(lit(6)),sum1(neg(R3),prod(w,R2),prod(W1,R1),prod(lit(5),sum1(prod(a,b),prod(w,w)),R1),prod(lit(10),w,W1,R))),
 neg(prod(lit(3),a,t,R1)),neg(prod(lit(3),a,atom(53),R)))
M=sum1(J2,neg(prod(lit(12),w,DH)))
for z in [M,DH]:support('M',z)
R0a,R1a,R2a,R3a,H3a,Ma=map(he,[R,R1,R2,R3,H3,M])
k,_,a,b,l,K,p,q,r,m0,m1,m2,f0,f1,f2,f3,n=names[:17]
w,x,d,e,g,h,j6,j7,j8,j9,j10,t,f,j,o=names[41:56]
def emit(v):
 print(' '.join(str(v).split()))
if __name__=='__main__':
 for f0t,flag in [(j,H3a),(e,R1a),(d,R0a)]:
  m=S.cancel(Ma.coeff(f0t)/flag.coeff(f0t))
  emit(S.factor(m))
  Ma=S.expand(Ma-m*flag)
 print('F',Ma)
 print('3',tr(M))
 print('H3',tr(H3))
 print('R',coeffs(R,lambda i,j:i==0 and j==2))
 print('R1',coeffs(R1,lambda i,j:i==0 and j==2))
