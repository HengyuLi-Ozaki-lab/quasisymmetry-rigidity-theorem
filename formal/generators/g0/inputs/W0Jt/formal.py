from start import *
import json
data=json.loads(P('logs/integer.json').read_text())
def lit0(expr,vs):
 expr=S.sympify(expr,locals={'v':V,'B':B,'C':C,'t':t})
 if expr.is_Integer:return polyexpr(expr,[])
 return polyexpr(hor(expr,vs),[None,None,None,vs[0] if len(vs)>1 else None,vs[1] if len(vs)>2 else None,t])
def declare(name,val,vs):
 return f'noncomputable def {name} : Expr68 := {lit0(val,vs)}\n'
src=''
for i in [3,4,5]:
 factor,p,den,q=data['p'+str(i)]
 assert int(factor)==1
 src+=declare('p'+str(i),p,[V,t])
 src+=declare('cut'+str(i),q,[B,C,t])
 src+=declare('den'+str(i),den,[])
for i in [4,5]:
 a,b,d,f=data['r'+str(i)]
 src+=declare('left'+str(i),a,[V,t])
 src+=declare('right'+str(i),b,[V,t])
 src+=f'noncomputable def scale{i} : ℕ := {d}\n'
 src+=declare('r'+str(i),f,[t])
emit('Data','CheckJt',src)
for i in [3,4,5]:
 emit(f'Reduce{i}','DataJt',f'''
theorem relation{i} : test ((linear den{i} cut{i} f{i} f2).term Term55.atom) (p{i}.term shift)=true :=
  by decide +kernel
''')
for i in [4,5]:
 emit(f'Univariate{i}','DataJt',f'''
theorem sylvester{i} : test ((linear left{i} right{i} p3 p{i}).term Term55.atom)
    (.mul (.lit scale{i}) (r{i}.term Term55.atom))=true := by decide +kernel
''')
a,b,d=data['final']
src=declare('bez4',a,[t])+declare('bez5',b,[t])+f'''
noncomputable def divisor : ℕ := {d}

theorem bezout : test ((linear bez4 bez5 r4 r5).term Term55.atom) (.lit divisor)=true :=
  by decide +kernel
'''
emit('Gcd','DataJt',src)
emit('Final','Reduce3Jt Reduce4Jt Reduce5Jt Univariate4Jt Univariate5Jt GcdJt',r'''
theorem noCommon (B C t : ℂ)
    (h2 : f2.read (env B C t 1)=0) (h3 : f3.read (env B C t 1)=0)
    (h4 : f4.read (env B C t 1)=0) (h5 : f5.read (env B C t 1)=0) : False := by
  have a := equal B C t h3 h2 relation3
  have b := equal B C t h4 h2 relation4
  have c := equal B C t h5 h2 relation5
  have s := eliminate (C-2*B) C t (u:=scale4) (by decide +kernel) a b sylvester4
  have u := eliminate (C-2*B) C t (u:=scale5) (by decide +kernel) a c sylvester5
  exact endgame (C-2*B) C t (u:=divisor) (by decide +kernel) s u bezout
''')
