from start import *
from math import gcd,lcm
import functools,itertools
def content(exprs,syms):
 cc=0
 for z in exprs:
  for y in S.Poly(z,*syms).coeffs():cc=gcd(cc,int(y))
 return cc
def reduce1(i):
 bsol=S.solve(fs[2].subs(C,V+2*B),B)[0]
 new=S.Poly(fs[i].xreplace({B:bsol,C:2*bsol+V}),V,t,domain=S.QQ)
 den,cleared=new.clear_denoms(convert=True)
 fac,small=cleared.primitive()
 y=S.Poly(S.expand(small.as_expr().subs(V,C-2*B)*fac-fs[i]*den),B,C,t)
 dv=y.exquo(S.Poly(fs[2],B,C,t))
 assert dv.domain==S.ZZ
 print('reduced',i,den,fac,len(small.terms()),len(dv.terms()),flush=True)
 return int(fac),small.as_expr(),int(den),dv.as_expr()
def polyres(data,f,g,i):
 # choose coefficient of V^0 in adjugate via the last rows Vandermonde free
 n,m=S.degree(f,V),S.degree(g,V)
 rows=[]
 for obj,num in [(f,m),(g,n)]:
  for j in range(num):
   rows.append([S.Poly(obj,V).nth(k-j) if k>=j else 0 for k in range(m+n)])
 mat=S.Matrix(rows)
 co=[]
 for j in range(m+n):
  co.append(S.expand((-1)**j*mat.minor_submatrix(j,0).det(method='domain-ge')))
 op=sum(co[k]*V**k for k in range(m))
 oq=sum(co[k+m]*V**k for k in range(n))
 res=S.expand(op*f+oq*g)
 assert not res.has(V)
 z=content([op,oq,res],[V,t])
 op,oq,res=[S.expand(e/z) for e in (op,oq,res)]
 mu,rr=S.Poly(res,t).primitive()
 for expr in [op,oq,rr.as_expr()]:
  print('Sylvester',i,S.Poly(expr,V,t).degree_list(),len(S.Poly(expr,V,t).terms()),len(str(expr)),flush=True)
 print('content',mu,flush=True)
 return op,oq,int(mu),rr.as_expr()
def euclid(f,g):
 a,b,r=S.gcdex(S.Poly(f,t,domain=S.QQ),S.Poly(g,t,domain=S.QQ))
 assert r.as_expr()==1
 d=lcm(int(a.clear_denoms()[0]),int(b.clear_denoms()[0]))
 x,y=[S.expand(z.as_expr()*d) for z in [a,b]]
 assert S.expand(x*f+y*g)==d
 print('gcd',len(str(d)),len(str(x)),len(str(y)),flush=True)
 return x,y,d
def solve():
 data={}
 for i in [3,4,5]:
  data['p'+str(i)]=reduce1(i)
 for i in [4,5]:
  data['r'+str(i)]=polyres(data,data['p3'][1],data['p'+str(i)][1],i)
 data['final']=euclid(data['r4'][-1],data['r5'][-1])
 return data
if __name__=='__main__':
 import json
 P('logs/witness.json').write_text(json.dumps({k:[str(v0) for v0 in v] for k,v in solve().items()}))
