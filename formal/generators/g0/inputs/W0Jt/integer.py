import math, json
import mathcert as M
from start import *
def addpair(g,f):
 p,q=g[0][-1],f[0][-1]
 n=len(g[0])-len(f[0])
 def sub(a,b):
  out=[i*q for i in a]+[0]*max(0,len(b)+n-len(a))
  for j,t0 in enumerate(b):out[j+n]-=p*t0
  while out and not out[-1]:out.pop()
  return out
 z=[sub(a,b) for a,b in zip(g,f)]
 gg=math.gcd(*(v for r in z for v in r))
 return [[i//gg for i in row] for row in z]
def euclid(f,g):
 def take(p):return list(map(int,S.Poly(p,t).all_coeffs()[::-1]))
 h,k=[take(f),[1],[]],[take(g),[],[1]]
 while len(k[0])>1:
  if len(h[0])<len(k[0]):h,k=k,h
  if len(k[0])==1:break
  h=addpair(h,k)
  assert h[0]
 assert len(k[0])==1
 def expr(x):return sum(z*t**i for i,z in enumerate(x))
 d=k[0][0]
 A,B=map(expr,k[1:])
 if d<0:A,B,d=-A,-B,-d
 print('degrees, constant bits',S.degree(A,t),S.degree(B,t),d.bit_length(),flush=True)
 assert S.expand(A*f+B*g)==d
 return A,B,d
if __name__=='__main__':
 M.euclid=euclid
 P('logs/integer.json').write_text(json.dumps({k:[str(v0) for v0 in v] for k,v in M.solve().items()}))
