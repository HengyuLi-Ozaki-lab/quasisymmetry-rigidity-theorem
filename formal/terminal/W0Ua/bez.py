"""Exact, integer sparse Macaulay reduction. Modular mode chooses the support only."""
from pathlib import Path
import math,sys,time
from functools import lru_cache
import sympy as S
H,Y,J=S.symbols('H Y J')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def terms(i):
 p=Path('logs/slow%d.txt'%i)
 return [{k:int(v) for k,v in S.Poly(S.sympify(e,locals={'H':H,'Y':Y,'J':J}),H,Y,J).terms()} for e in p.read_text().splitlines()]
def mon(i,n=32):return i[0]*n*n+i[1]*n+i[2]
def decode(k):return k//1024,(k//32)%32,k%32
def vec(i):return [{mon(k):v for k,v in row.items()} for row in terms(i)]
def learn(f,w,cap=21):
 def deg(k):
  x,y,z=decode(k)
  return w*x+y+z
 def key(k):return (deg(k),*decode(k))
 step=[]
 for i,row in enumerate(f):
  d=max(map(deg,row))
  for x in range((cap-d)//w+1):
   for y in range(cap-d-w*x+1):
    for z in range(cap-d-w*x-y+1):
     m=mon((x,y,z))
     step.append((d+deg(m),i,m))
 return sorted(step),key
def pivot(f,w=1,cap=20,prime=1000003):
 plan,key=learn(f,w,cap)
 lead={}; support=[];im={}
 ss=0;last=-1
 order={m+n:key(m+n) for _,i,m in plan for n in f[i]}
 for d,i,m in plan:
  if d!=last:
   if last>=0:print(last,len(lead),sum(map(len,lead.values())),round(time.time()-t,2),flush=True)
   last=d
  row={m+k:c%prime for k,c in f[i].items() if c%prime}
  while row:
   k=max(row,key=order.get)
   if k not in lead:
    a=pow(row[k],-1,prime)
    lead[k]={n:v*a%prime for n,v in row.items()}
    support.append((i,m,k))
    if k==0:
     print('w',w,'degree',d,'size',len(lead),'terms',sum(map(len,lead.values())),'support',[sum(1 for j,_,_ in support if j==r) for r in range(4)],'sec',round(time.time()-t,3),flush=True)
     return support
    break
   a=row[k]
   for n,c in lead[k].items():
    v=(row.get(n,0)-a*c)%prime
    if v:row[n]=v
    elif n in row:del row[n]
 return []
def exact(f,support,w):
 # Use only pivot columns (monomials). If the result has other terms, reject it below.
 rows={};hist={}
 cols={k for _,_,k in support}
 def key(k):x,y,z=decode(k);return (w*x+y+z,x,y,z)
 order={k:key(k) for k in cols}
 import fractions
 Q=fractions.Fraction
 for j,(i,m,p) in enumerate(support):
  row={k+m:v for k,v in f[i].items() if k+m in cols}
  # den*W= sum numerator[t]*W_t, where W_t are previously solved pivots or the original generator
  # Store each elementary operation (r_i <- (a*r_i - b*r_t)/g).
  track=[]
  while (k:=max(row,key=order.get))!=p:
   den=rows[k][k]
   gcd=math.gcd(den,row[k])
   a,b=den//gcd,row[k]//gcd
   if a!=1:row={u:v*a for u,v in row.items()}
   for u,v in rows[k].items():
    c=row.get(u,0)-v*b
    if c:row[u]=c
    elif u in row:del row[u]
   g=math.gcd(*row.values())
   if g>1:row={x:y//g for x,y in row.items()}
   track.append((k,a,b,g))
  rows[p]=row;hist[p]=track
  if j%40==0:print('pivot',j,len(row),len(track),max(abs(v).bit_length() for v in row.values()),round(time.time()-t,3),flush=True)
 assert list(rows[0])==[0]
 coef={0:Q(1,rows[0][0])}
 ans=[{} for i in range(4)]
 for j,(i,m,p) in enumerate(reversed(support)):
  a=coef.pop(p,0)
  if not a:continue
  for k,c,b,g in reversed(hist[p]):
   if g!=1:a=a/g
   coef[k]=coef.get(k,0)-a*b
   a=a*c
  ans[i][m]=a
  if j%50==0:print('back',j,len(coef),round(time.time()-t,2),flush=True)
 assert not coef
 den=math.lcm(*(x.denominator for a in ans for x in a.values()))
 sol=[{k:v.numerator*(den//v.denominator) for k,v in a.items() if v} for a in ans]
 raw={0:-den}
 for a,b in zip(sol,f):
  for k,v in a.items():
   for e,g in b.items():raw[k+e]=raw.get(k+e,0)+v*g
 assert not any(raw.values()),{k:v for k,v in raw.items() if v}
 print('exact',len(str(den)),[len(v) for v in sol],max(len(str(c)) for v in sol for c in v.values()),round(time.time()-t,2),flush=True)
 return den,sol
if __name__=='__main__':
 i=int(sys.argv[1]);w=int(sys.argv[2]);f=vec(i)
 t=time.time()
 support=pivot(f,w,cap=int(sys.argv[3]))
 if 'solve' in sys.argv:
  d,a=exact(f,support,w)
  Path(f'logs/cert{i}.txt').write_text(str((d,a))+'\n')
