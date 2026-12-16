"""Emit the Lean proofs. Python chooses identities; Lean checks their complete content."""
from basis import *
import ast,sys
sys.set_int_max_str_digits(0)
root='QSR.Integration.Ord.AxisField.Lower.Labels0au'
head='''noncomputable section
namespace '''+root+'''.CheckHa
open PackT
set_option maxHeartbeats 900000000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 90000
variable {E : Type} [_root_.Field E] [CharZero E]

'''
end='\nend '+root+'.CheckHa\n'
lean=Path('../W0au/Defs0au.lean').read_text()
def write(name,src):Path(name+'.lean').write_text(src)
def parse(s):
 def f(x):
  if isinstance(x,ast.Name):return '(.atom %s)'%('HLVG'.index(x.id)+3)
  if isinstance(x,ast.Constant):return '(.lit %s)'%x.value
  if isinstance(x,ast.UnaryOp) and isinstance(x.op,ast.USub):return '(.neg %s)'%f(x.operand)
  if isinstance(x,ast.BinOp):
   if isinstance(x.op,ast.Pow):return '(.pow %s %s)'%(f(x.left),x.right.value)
   return '(.%s %s %s)'%({ast.Mult:'mul',ast.Add:'add',ast.Sub:'sub'}[type(x.op)],f(x.left),f(x.right))
  raise ValueError(ast.dump(x))
 return f(ast.parse(s.strip().replace('^','**'),mode='eval').body)
def tree(op,items):
 if not items:return '(.lit 0)'
 if len(items)==1:return items[0]
 m=len(items)//2
 return '(.%s %s %s)'%(op,tree(op,items[:m]),tree(op,items[m:]))
def positive(c):return '(.lit '+str(c)+')'
def signed(c):return positive(c) if c>=0 else '(.neg '+positive(-c)+')'
def poly(seq):
 terms=[]
 for i,c in seq:
  m=[signed(c)]
  for j,h in enumerate(i):
   if h:m.append('(.atom %s)'%(j+3) if h==1 else '(.pow (.atom %s) %s)'%(j+3,h))
  terms.append(tree('mul',m))
 return tree('add',terms)
def define(n,s):return 'noncomputable def '+n+' : Term55 := '+s+'\n'
def front(k):
 K=k.upper()
 mu,ps,mat=setup(k)
 us=mu.as_expr()
 mult=S.cancel(S.sympify(raw['profiles'][int(k=='b')]['M'])/us)
 p='import BaseHa\n'+head
 p+=define(k+'mu',parse(str(us)))
 for n in range(6,11):
  f=k+str(n);s=lean.split('noncomputable def '+f+' ')[1].split(':=')[1].split('\n\n')[0].strip()
  p+=define(k+'p'+str(n),parse(s))
 p+='''
theorem '''+k+'''premises (H L V G : E) (m : '''+k+'''M L ≠ 0) (v : '''+k+'''Rows H L V G) :
    eval (point H L V G) '''+k+'''mu ≠ 0 ∧
    '''+' ∧\n    '.join('eval (point H L V G) '+k+'p'+str(n)+' = 0' for n in range(6,11))+''' := by
  refine ⟨?_, v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
  intro bad
  apply m
  change ('''+str(us).replace('**',' ^ ')+''' : E) = 0 at bad
  unfold '''+k+'''M
  linear_combination ('''+str(mult)+''') * bad
'''
 write('Data'+K+'Ha',p+end)
def syzygies(k):
 mu,ps,mat=setup(k)
 _,target=get(k)
 for idx,(u,v,j) in enumerate([(0,1,2),(0,1,3),(0,1,4),(1,2,3)]):
  a,b,c=mat[u,:];m,n,e=mat[v,:]
  d=a*n-b*m;dx=b*e-n*c;dy=m*c-a*e
  if not idx:f,g,W=mat[2,0],mat[2,1],d
  else:
   co=lambda r,s:ps[j].coeff_monomial(V**r*G**s)
   f=co(2,0)*(dx+d*V)+co(1,1)*dy+co(1,0)*d
   g=co(0,2)*(dy+d*G)+co(1,1)*d*V+co(0,1)*d
   W=d*d
  rows=[u,v,j]
  t=[S.Poly(z,H,L,V,G) for z in [m*g-n*f,b*f-a*g,W]]
  red=sum((S.Poly(ps[i].as_expr(),H,L,V,G)*z for z,i in zip(t,rows)),S.Poly(0,H,L,V,G))
  f=S.Poly(red.as_expr(),H,L)
  fac=f.exquo(target[idx])
  power=0
  while fac.total_degree()>0:
   fac=fac.exquo(S.Poly(mu.as_expr(),H,L));power+=1
  D=int(fac.as_expr())
  if D<0:t=[-z for z in t];D=-D
  assert D>0
  print(k,idx,'powers',power,'constant',len(str(D)),'support',[len(z.terms()) for z in t],flush=True)
  yield rows,t,D,power,target[idx]
def projected(k):
 K=k.upper()
 p='import Data'+K+'Ha\n'+head
 statements=[]
 for i,(rows,s,d,j,t) in enumerate(syzygies(k)):
  tag=k+'f'+str(i)
  p+=define(tag,poly(t.terms()))
  for c,g in zip('uvw',s):p+=define(tag+c,poly(g.terms()))
  p+='theorem '+tag+'Cert : elimination '+' '.join([tag+c for c in 'uvw']+[k+'p'+str(i+6) for i in rows]+[k+'mu',tag,str(d),str(j)])+' = true := by decide +kernel\n'
  statements.append('deduct e m '+' '.join('p'+str(j+6) for j in rows)+' '+tag+'Cert (by decide)')
 p+='\ntheorem '+k+'project (H L V G : E) (pm : '+k+'M L ≠ 0) (v : '+k+'Rows H L V G) :\n    '
 p+=' ∧\n    '.join('eval (point H L V G) '+k+'f'+str(i)+' = 0' for i in range(4))+' := by\n'
 p+='  obtain ⟨m,p6,p7,p8,p9,p10⟩ := '+k+'premises H L V G pm v\n  have e := unit H L V G\n'
 p+='  exact ⟨'+',\n    '.join(statements)+'⟩\n'
 write('Project'+K+'Ha',p+end)
def last(k):
 K=k.upper()
 data=json.loads(Path('coeff_'+k+'.json').read_text())
 assert data['power']==0
 p='import Project'+K+'Ha\n'+head
 for i,terms in enumerate(data['terms']):p+=define(k+'z'+str(i),poly([((r,s),int(c)) for r,s,c in terms]))
 p+='theorem '+k+'noRoot : finalCheck '+' '.join(k+s+str(i) for s in ['z','f'] for i in range(4))+' '+data['d']+' = true := by decide +kernel\n'
 p+='\ntheorem '+k+'impossible (H L V G : E) (pm : '+k+'M L ≠ 0) (v : '+k+'Rows H L V G) : False := by\n'
 p+='  obtain ⟨a,b,c,d⟩ := '+k+'project H L V G pm v\n  exact impossible (unit H L V G) a b c d '+k+'noRoot (by decide)\n'
 write('Check'+K+'Ha',p+end)
def finish():
 p='import CheckAHa\nimport CheckBHa\nnamespace '+root+'\nvariable {E : Type} [_root_.Field E] [CharZero E]\n'
 for k in 'ab':
  p+='\ntheorem no'+k.upper()+' (H L V G : E) (m : '+k+'M L ≠ 0) (v : '+k+'Rows H L V G) : False :=\n  CheckHa.'+k+'impossible H L V G m v\n'
 write('FinalHa',p+'\nend '+root+'\n')
 write('scope','import FinalHa\n'+'\n'.join('#check @'+root+'.no'+k+'\n#print axioms '+root+'.no'+k for k in 'AB')+'\n')
if __name__=='__main__':
 for k in 'ab':front(k)
 for k in 'ab':projected(k);last(k)
 finish()
