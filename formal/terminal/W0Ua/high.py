from slow import *
Z1=S.symbols('z0:6');U1=S.symbols('u0:6');V1=[Y,*S.symbols('v1:6')]
Z1=[1,*Z1[1:]];U1=[S.S.Half,*U1[1:]]
@lru_cache(None)
def table(d):
 data=list(zip(Z1[:d+1],U1[:d+1],V1[:d+1]))
 vs=vars_(data)
 a0=drift(vs[xs[0]],vs[Z])[d]+ml(vs[Z],vs[Z])[d]-2*vs[ts[0]][d-1]+(L if d==1 else -M if d==2 else 0)
 res={'W':S.expand(a0)}
 for c in ('RHJ' if d<4 else 'RJ'):
  res[c]=coeff(c,vs,d,False)
 return res
def step(c,dd=4):
 sub=adapt(c)
 eq=[]
 for d in range(1,dd+1):
  res=table(d)
  W,P,Q=Z1[d],U1[d],V1[d]
  # W1,R1,H1 ; R2,J2,H2 ; W3,J3,H3 ; W4,R4
  print('start',d,'sizes',[len(S.Add.make_args(g)) for g in res.values()],flush=True)
  if d==2:
   res['B']=S.expand(res['J']+(9*X+12)*res['R'])
  for tag,x0 in ([('B',W),('R',P)] if d==2 else [('W',W),('J' if d==3 else 'R',P)])+([('H',Q)] if d<4 else []):
   e=S.expand(res[tag].xreplace(sub))
   jac=e.coeff(x0)
   assert jac.is_number and jac!=0,(d,tag,jac)
   y0=S.expand((x0-e/jac))
   sub[x0]=y0
   assert not any(z in y0.free_symbols for z in (W,P,Q)),(d,tag,y0)
   print('pivot',tag,x0,jac,len(S.Add.make_args(y0)),flush=True)
  v=S.expand(res['?JWRJ'[d]].xreplace(sub))
  w=S.Poly(v,H,Y,J).clear_denoms(convert=True)[1].primitive()[1]
  eq.append(w.as_expr())
  print('row',d,'size',len(w.terms()),'degrees',w.degree_list(),w.total_degree(),'value',str(w.as_expr())[:320],flush=True)
  if d>=2:
   mod=1000003
   basis=S.groebner(eq,H,Y,J,order='grevlex',modulus=mod)
   print('GB',d,len(basis),str(basis)[:160],flush=True)
 return sub,eq
if __name__=='__main__':
 for i in range(2):
  sub,eq=step(i)
  Path(f'logs/slow{i}.txt').write_text('\n'.join(map(str,eq))+'\n')
