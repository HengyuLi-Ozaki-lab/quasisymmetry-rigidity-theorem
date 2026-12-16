"""Parse both rational and unscaled rank tests without evaluating Lean code."""
import ast,csv,re,hashlib
from pathlib import Path
import sympy as S
if not __debug__:raise RuntimeError('Run without -O')
home=Path(__file__).resolve().parents[1]
source=home.parent/'formal/clean/src/Linear87.lean'
print(source.name,hashlib.sha256(source.read_bytes()).hexdigest())
names='d f z M L U q r N T V C E'.split()
sym={s:S.Symbol(s) for s in names+['a','w','l','ν']}
a,w,l,t=[sym[s] for s in ('a','w','l','ν')]
def expr(n):
    if isinstance(n,ast.Name): return sym[n.id]
    if isinstance(n,ast.Constant) and type(n.value)==int: return S.Integer(n.value)
    if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub): return -expr(n.operand)
    if isinstance(n,ast.BinOp):
        x,y=expr(n.left),expr(n.right)
        return {ast.Mult:lambda:x*y,ast.Div:lambda:x/y,ast.Add:lambda:x+y,ast.Sub:lambda:x-y}[type(n.op)]()
    raise ValueError(n)
def read(name):
    s=source.read_text().split('theorem '+name+' {')[1].split(' := by')[0]
    group=re.findall(r'^\s*\(([PHG]\d) : (.*?) = 0\)',s,re.M)
    assert len(group)==13
    v=[sym[s] for s in names]
    eq=[expr(ast.parse(f,mode='eval').body) for _,f in group]
    A,b=S.linear_eq_to_matrix(eq,v)
    assert b==S.zeros(13,1)
    return [n for n,_ in group],A
rows,A=read('rational87')
rows2,B=read('centre_kernel87')
T=S.diag(*([1]*6+[t]*5+[1,a*w]))
T[11,12]=-a*l*t
K=S.diag(*([1]*5+[t]*4+[1]*4))
assert rows==rows2 and all(S.rem(v,2*t**2-1,t)==0 for v in K*B-A*T)
print('PASS exact change of basis, both signs, det T',S.factor(T.det()))
det=A.det(method='bareiss')
print('determinant',det)
assert det!=0
out=home/'tmp/radial.csv'
out.parent.mkdir(exist_ok=True,parents=True)
with out.open('w',newline='') as f:
    z=csv.writer(f,lineterminator='\n');z.writerow(['row']+names)
    for i,r in enumerate(rows):z.writerow([r]+list(A.row(i)))
assert out.read_bytes()==(home/'tables/radial.csv').read_bytes()
print('PASS',rows,'rational rank 13')
I=[0,1,5,2,6,3,7,4,8,9,10,11,12]
J=[1,2,7,3,8,4,9,5,10,0,6,11,12]
Q=A[I,J]
assert Q[:9,:9].is_lower and set(Q[:9,:9].diagonal())=={2,-2}
R=Q[9:,9:]-Q[9:,:9]*Q[:9,:9].inv()*Q[:9,9:]
assert R.det()==-S.Rational(3,4)
print('remaining variables',[names[i] for i in J[9:]])
print('Schur complement',R,'determinant',R.det())
print('4R inverse',(4*R).inv())
print('PASS nine pivots and four-dimensional reduction')
# Export a small standalone proof of the reduced, four-variable contradiction.
D=4*R
assert D==S.Matrix([[44,-20,8,28],[-32,4,2,16],[-18,30,-14,-64],[200,-102,37,134]])
assert D.det()==-192
terms=['d','q','C','E']
def add(coeffs,labels):
    return ' + '.join('('+str(k)+') * '+n for k,n in zip(coeffs,labels) if k)
src=['import Mathlib.Tactic','','namespace QSRPaper',
     '/- The Schur complement after the nine triangular pivots in case 3. -/',
     'theorem radialFour {F : Type*} [Field F] [CharZero F] (d q C E : F)']
for i in range(4):
    src.append('    (g'+str(i)+' : '+add(D.row(i),terms)+' = 0)')
src.extend(['    : d = 0 ∧ q = 0 ∧ C = 0 ∧ E = 0 := by','  refine ⟨?_, ?_, ?_, ?_⟩'])
for i in range(4):
    src.append('  · linear_combination '+add(D.inv().row(i),['g0','g1','g2','g3']))
src.extend(['end QSRPaper','#print axioms QSRPaper.radialFour',''])
if '--emit' in __import__('sys').argv:
    (home/'lean/Radial.lean').write_text('\n'.join(src))
else:
    assert (home/'lean/Radial.lean').read_text()=='\n'.join(src)
    print('PASS reduced Lean input matches the computed four rows')
