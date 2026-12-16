from scan import *
import itertools
def pr(p):return S.Poly(p,H,L).primitive()[1]
def cut(p,m):
 t=p
 while True:
  q,r=t.div(S.Poly(m.as_expr(),H,L))
  if not r.is_zero:return t
  t=q
def get(k):
 mu,ps,mat=setup(k)
 A=pr(mat.det())
 rows=[cut(A,mu)]
 for u,v,j in [(0,1,3),(0,1,4),(1,2,3)]:
    i,h,c=mat[u,:];m,n,e=mat[v,:]
    d=i*n-h*m;dx=h*e-n*c;dy=m*c-i*e
    f=pr(sum(w*dx**r*dy**s*d**(2-r-s) for (r,s),w in ps[j].terms()))
    rows.append(cut(f,mu))
 return mu,rows
def weighted(a,b,bound):
 for r in range(bound//a+1):
  for s in range((bound-a*r)//b+1):yield (r,s)
def matrix(rows,mu,a,b,N,powr):
 F=[{(int(r),int(s)):int(c) for (r,s),c in p.terms()} for p in rows]
 trg=S.Poly(mu.as_expr()**powr,H,L)
 Rt={(int(r),int(s)):int(c) for (r,s),c in trg.terms()}
 bound=[max(a*r+b*s for r,s in p) for p in F]
 mons=list(weighted(a,b,N))
 labels=[(j,m,n) for j,d in enumerate(bound) for m,n in weighted(a,b,N-d)]
 cols=[{(r+m,s+n):c for (r,s),c in F[j].items()} for j,m,n in labels]+[Rt]
 return mons,labels,cols
def profile(rows,mu,a,b,N,powr,P=100000007):
 mons,labels,cols=matrix(rows,mu,a,b,N,powr)
 rank={}
 for i,col in enumerate(cols):
   C={k:v%P for k,v in col.items() if v%P!=0}
   while C:
     k=max(C)
     if k not in rank:
       c=pow(C[k],-1,P)
       rank[k]=(i,{j:v*c%P for j,v in C.items()})
       break
     q=C[k]
     for j,v in rank[k][1].items():
       d=(C.get(j,0)-q*v)%P
       if d:C[j]=d
       else:C.pop(j,None)
 return len(mons),len(labels),len(rank),not C,[(k,v[0]) for k,v in rank.items()]
if __name__=='__main__':
 for k in ('a','b'):
  mu,rows=get(k)
  print('case',k,flush=True)
  for a,b in [(1,1),(2,1),(3,2),(4,3)]:
   deg=[max(a*r+b*s for (r,s),c in p.terms()) for p in rows]
   print(a,b,deg,flush=True)
   for n in range(max(deg),36*b):
    if sum(1 for d in deg for _ in weighted(a,b,n-d))<sum(1 for _ in weighted(a,b,n))*0.8: continue
    m=profile(rows,mu,a,b,n,6)
    print('degree',n,m[:4],flush=True)
    if m[3]:break
