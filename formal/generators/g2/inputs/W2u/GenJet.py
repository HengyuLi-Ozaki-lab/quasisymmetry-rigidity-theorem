from pathlib import Path
import ast,sys
formula="""
e=v3
p=v11-2
t=v0
s=2*v2
z=v4
a=v1*v2
b=v12
w=v10
L=v13
r=-v1/(2*v2)
q=-p*(p+2)+e*v5
f=q+2*p**2
h=(-2*p-2)*q+e*v7+7*p*q+6*p**3
d=2+e*v6
n=p+2+e*v6
g=e*v8+n*d
i=e*v9+(q+e*v8)*d+n*(e*v8)+(p+n)*g
A=s*(1-e*w)+e*z
w1=A/t-w**2-a*b
B=s*(p-e**2*w1)+e*(z*d)
w2=(B-2*A)/t-2*e*w*w1
C=s*(f-e**2*w2)+e*(z*g)
w3=(C-4*B+(4-2*p)*A)/t-2*e**2*w1**2-2*e*w*w2
D=s*(h-e**2*w3)+e*(z*i)
u=r*(a*L*e-a**2*e**2/t-A)
v=r*(2*a**2*e**2/t-B)
j4=r*(-a**2*e**2*(4-2*p)/t-C)
j5=r*(-a**2*e**2*(-8+12*p-2*f)/t-D)
"""
def enc(x):
 if isinstance(x,ast.Name):return '(.atom '+x.id[1:]+')' if x.id[0]=='v' and x.id[1:].isdigit() else x.id
 if isinstance(x,ast.Constant):return f'(.lit {x.value})'
 if isinstance(x,ast.UnaryOp):return '(.neg '+enc(x.operand)+')'
 if isinstance(x.op,ast.Pow):return f'(.pow {enc(x.left)} {x.right.value})'
 return '(.'+{ast.Add:'add',ast.Sub:'sub',ast.Mult:'mul',ast.Div:'div'}[type(x.op)]+' '+enc(x.left)+' '+enc(x.right)+')'
src='noncomputable def J (j : ℕ) : Term55 :=\n'
for x in ast.parse(formula).body:src+=f'  let {x.targets[0].id} : Term55 := {enc(x.value)}\n'
src+="""  if j=0 ∨ j=2 then .lit 1 else
  if 3≤j ∧ j≤16 then .atom (j+9) else
  if j=41 then w else
  if j=42 then .lit 1 else
  if j=43 then p else
  if j=44 then f else
  if j=45 then h else
  if j=52 then u else
  if j=53 then v else
  if j=54 then j4 else
  if j=55 then j5 else .lit 0
"""
p=Path('Jets2u.lean')
f=Path('Jet.in').read_text().replace('INPUTJET',src)
if '--write' in sys.argv:p.write_text(f)
assert p.read_text()==f
print('PASS jet source')

