from collections import Counter
from pathlib import Path
exec(Path('../W1t/smoke.py').read_text().split('from pathlib import Path')[1].split('def wt(i):')[0])
k=atom(0);w=atom(41);a=atom(2);b=atom(3);t=atom(52);x=atom(42)
def prod(*X):
 p=lit(1)
 for z in X:p=mul(p,z)
 return p
def sum1(*X):
 p=lit(0)
 for z in X:p=plus(p,z)
 return p
P={c:g[v] for c,v in d['roots'].items()}
R,R1,R2,R3=[P['R'+str(i)] for i in range(4)]
H=sum1(P['Y0'],prod(k,k,inv(lit(6)),sum1(neg(R2),prod(w,R1),prod(lit(5),sum1(prod(a,b),prod(w,w)),R))))
P['H']=H
def faces(z):
 b,d,s,ps=z
 return {(i%B-d,sum((i>>(j*16))%B for j in range(52,62))) for i in ps}
def support(c,z):
 b,d,s,ps=z
 C=Counter((i%B-d,sum((i>>(j*16))%B for j in range(52,62))) for i in ps)
 print(c,len(ps),[(e,C[e]) for e in sorted(C) if any(max(p*i+q*j for i,j in C)==p*e[0]+q*e[1] for p,q in [(1,0),(10,1),(1,1),(9,10),(5,6),(3,4),(2,3),(3,5),(5,9),(9,17),(1,2)])])
def printface(z,h):
 from fractions import Fraction
 b,d,s,ps=z
 for i,v in ps.items():
  m=i-d*A
  if (i%B-d,sum((i>>(j*16))%B for j in range(52,62)))!=h:continue
  print(Fraction(v,s),*[str(j)+'^'+str((i>>(j*16))%B-d*(j in [0,2])) for j in range(62) if (i>>(j*16))%B!=d*(j in [0,2])])
if __name__=='__main__':
 for c,z in P.items():support(c,z)
