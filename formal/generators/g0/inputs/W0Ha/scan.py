from pathlib import Path
import json
import sympy as S
H,L,V,G=S.symbols('H L V G')
raw=json.loads(Path('../W0au/normal.json').read_text())
def setup(k):
 M=S.sympify(raw['profiles'][int(k=='b')]['M'])
 mu=S.Poly(M.as_numer_denom()[0],L).primitive()[1]
 ps=[S.Poly(S.sympify(raw[k+str(i)][0]),V,G) for i in range(6,11)]
 mat=S.Matrix([[p.coeff_monomial(m) for m in [V,G,1]] for p in ps[:3]])
 return mu,ps,mat
def meta(p):
 return f'{len(p.terms())} terms {p.degree_list()} longest {max(len(str(u)) for u in p.coeffs())}'
def test(k):
 mu,ps,mat=setup(k)
 print('case',k,mu,flush=True)
 for j,p in enumerate(ps):
  f=S.Poly(p.as_expr(),H,L,V,G)
  print(6+j,meta(f),'cont',f.content(),flush=True)
 A=S.Poly(mat.det(),H,L).primitive()[1]
 print('A',meta(A),'factors',[(u.degree_list(),i) for u,i in S.factor_list(A)[1]],flush=True)
 rs=[]
 for u,v,j in [(0,1,3),(0,1,4),(1,2,3)]:
    i,h,c=mat[u,:];m,n,e=mat[v,:]
    d=i*n-h*m;dx=h*e-n*c;dy=m*c-i*e
    f=S.Poly(sum(w*dx**r*dy**s*d**(2-r-s) for (r,s),w in ps[j].terms()),H,L).primitive()[1]
    print('f',u,v,j,meta(f),'factors',[(u.degree_list(),i) for u,i in S.factor_list(f)[1]],flush=True)
    R=S.Poly(A.resultant(f),L).primitive()[1]
    print('R',meta(R),'factors',[(u.degree_list(),i) for u,i in S.factor_list(R)[1]],flush=True)
    rs.append(R)
 print('gcd',S.factor(S.gcd_list([p.as_expr() for p in rs])),flush=True)
if __name__=='__main__':
 for k in ('a','b'):test(k)
