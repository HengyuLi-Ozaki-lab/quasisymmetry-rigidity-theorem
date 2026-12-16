"""Construct a direct bivariate Bézout identity using modular pivot selection,
p-adic lifting, rational reconstruction and an exact integer relation check."""
from basis import *
import sys,math,time
sys.set_int_max_str_digits(0)
P=100000007
def inverse(A):
 N=len(A)
 U=[[int(i==j) for j in range(N)] for i in range(N)]
 a=[[x%P for x in row] for row in A]
 for i in range(N):
  j=next(j for j in range(i,N) if a[j][i])
  a[i],a[j]=a[j],a[i];U[i],U[j]=U[j],U[i]
  c=pow(a[i][i],-1,P)
  a[i]=[c*x%P for x in a[i]];U[i]=[c*x%P for x in U[i]]
  for j in range(N):
    if j==i or not a[j][i]:continue
    c=a[j][i]
    a[j]=[(x-c*y)%P for x,y in zip(a[j],a[i])]
    U[j]=[(x-c*y)%P for x,y in zip(U[j],U[i])]
 return U
def recon(x,m):
 d,e=0,1;r,s=m,x
 # Early rejection on almost all incomplete lifts.
 b=math.isqrt(m>>7)
 while s>b:
  a,t=divmod(r,s)
  r,s=s,t;d,e=e,d-a*e
 return abs(e) if 0<abs(e)<=b else 0
def lift(A,b):
 M=inverse(A)
 N=len(A)
 sparse=[[(j,v) for j,v in enumerate(row) if v] for row in A]
 x=[0]*N;m=1
 y=b
 t0=time.monotonic()
 for i in range(1,9001):
  u=[z%P for z in y]
  d=[sum(v*z for v,z in zip(row,u))%P for row in M]
  y=[(z-sum(v*d[j] for j,v in row))//P for row,z in zip(sparse,y)]
  x=[v+m*z for v,z in zip(x,d)]
  m*=P
  if i%100==0:
   print('step',i,'bits',m.bit_length(),'sec',round(time.monotonic()-t0,2),flush=True)
  if i%100:continue
  D=recon(sum((j+1)*v for j,v in enumerate(x))%m,m)
  if not D:continue
  print('candidate', D.bit_length(),flush=True)
  for attempt in range(10):
   tx=[(v*D+m//2)%m-m//2 for v in x]
   faulty=next((row for row,f in zip(sparse,b) if sum(v*tx[j] for j,v in row)!=f*D),None)
   if faulty is None:return D,tx
   j=max((j for j,v in faulty),key=lambda j:abs(tx[j]))
   den=recon(x[j],m)
   if not den or D%den==0:break
   D=math.lcm(D,den)
 raise RuntimeError('no reconstruction')
def build(k,params,mexp):
 mu,rows=get(k)
 m,n,r,yes,indices=profile(rows,mu,*params,mexp,P)
 print(k,'profile',params,mexp,m,n,r,yes,flush=True)
 if not yes:return False
 mons,labels,cols=matrix(rows,mu,*params,mexp)
 mm=[key for key,_ in indices]
 ii=[i for _,i in indices]
 A=[[cols[j].get(key,0) for j in ii] for key in mm]
 b=[cols[-1].get(key,0) for key in mm]
 d,u=lift(A,b)
 out=[{} for _ in rows]
 for j,h in zip(ii,u):
  if not h:continue
  f,r,s=labels[j]
  out[f][r,s]=h
 for key in mons:
  assert sum(cols[j].get(key,0)*h for j,h in zip(ii,u))==cols[-1].get(key,0)*d
 print(k,'denominator digits',len(str(d)),'max digits',max(len(str(z)) for z in u),
     'support',[len(z) for z in out],flush=True)
 path=Path(f'coeff_{k}.json')
 nz=[[list(i)+[str(v)] for i,v in sorted(f.items())] for f in out]
 data=json.dumps({'power':mexp,'d':str(d),'terms':nz},separators=(',',':'))
 if '--write' in sys.argv:path.write_text(data+'\n')
 assert path.read_text().strip()==data
 return True
if __name__=='__main__':
 for k,param in [('a',(2,1,26)),('b',(1,1,19))]:
   for p in (0,1,2,3,4,5,6):
    if build(k,param,p):break
