"""Encode normalization with rational constants via exact PackT certificates."""
from normalize import *
def polyexpr(expr,vs,denominator=True):
 if expr in vs:return f'(.atom {vs.index(expr)})'
 expr=S.sympify(expr)
 if expr.is_Integer:
  return f'(.neg (.lit {-expr}))' if expr<0 else f'(.lit {expr})'
 if expr.is_Rational:return f'(.div {polyexpr(expr.p,vs)} (.lit {expr.q}))'
 if expr.is_Pow and expr.exp.is_Integer:
  if expr.exp<0:return f'(.inv {polyexpr(expr.base**(-expr.exp),vs)})'
  return f'(.pow {polyexpr(expr.base,vs)} {expr.exp})'
 if expr.is_Add or expr.is_Mul:
  if denominator and expr.is_Mul:
   num,den=S.fraction(expr)
   if den!=1:return f'(.div {polyexpr(num,vs)} {polyexpr(den,vs)})'
  def tree(ls):
   m=len(ls)
   if m==1:return polyexpr(ls[0],vs)
   return f'(.{"add" if expr.is_Add else "mul"} {tree(ls[:m//2])} {tree(ls[m//2:])})'
  return tree(expr.args)
 raise ValueError(expr)
def term(name,expr,vs):
 return f'noncomputable def {name} : Term55 := {polyexpr(expr,vs)}\n'
def mapping(name,exprs):
 body=''.join(f'  if i={j} then {polyexpr(q0,sv)} else\n' for j,q0 in enumerate(exprs[:-1]))
 return f'noncomputable def {name} (i : ℕ) : Term55 :=\n{body}  {polyexpr(exprs[-1],sv)}\n'
def produce():
 main='import CutGg\n'+head
 main+=mapping('actualJet',[actual[z] for z in vlist])
 main+=mapping('unitJet',[norm.get(z,z) for z in nv])
 main+=term('squareJet',θ**2-e2,sv)
 emit('CoordsGg',main+end)
 for tag in 'RHJ':
  den=P=S.Poly(normal(tag),*nv).clear_denoms()[0]
  P=hor(S.expand(normal(tag)*den),[s,*reversed(V),*reversed(U),Z])
  rawproof=S.expand(den*proof(tag))
  rem=hor(rawproof,[s,*reversed(V),*reversed(U),Z,θ])
  src=f'import CoordsGg\nimport Raw{tag}Gg\n'+head
  src+=term(f'scale{tag}',scales[tag],sv)
  src+=term(f'quot{tag}',rem,sv)
  src+=f'''noncomputable def den{tag} : ℕ := {den}

noncomputable def unit{tag} : Expr68 := {polyexpr(P,nv)}

theorem valid{tag} : check row5{tag} unit{tag} actualJet unitJet den{tag} scale{tag} squareJet quot{tag}=true :=
  by decide +kernel
'''
  emit('Test'+tag+'Gg',src+end)
if __name__=='__main__':produce()
