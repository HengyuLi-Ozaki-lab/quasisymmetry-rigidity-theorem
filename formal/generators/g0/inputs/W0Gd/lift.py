"""Build the shifted chart and list the first four exact torsion corrections."""
from pathlib import Path
import sys, ast, sympy as S
from shift import names, L,V, w, x, ts, I, a,b,k,l
dest=Path('.')
pre='''noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}
'''
end='\nend QSR.Integration.Ord.AxisField.Lower.ShearGd\n'
def emit(n,S0):
 p=dest/(n+'.lean')
 if '--write' in sys.argv and (not p.exists() or p.read_text()!=S0):p.write_text(S0)
 assert p.read_text()==S0
 print(n,len(S0),flush=True)
def phys():
 body=Path('../W0Gc/PhysGc.lean').read_text().split('theorem physical')[1].split('end QSR')[0]
 body=body.replace('g : Chart h O e κ','g : Origin h O e i κ ι').replace('torque h','Vt h i').replace('symbolW0q h r','shifted h r i').replace('basis_ne h r','basis_ne h r').replace('t^(1:ℤ)*W h','t^(1:ℤ)*Z h i').replace('];exact as_member g.hw','];exact as_member g.zz').replace('have tg (i : ℕ)','have tg (j : ℕ)').replace('q.2+(i:ℤ)','q.2+(j:ℤ)').replace('p.2+(i:ℤ)','p.2+(j:ℤ)').replace('δ^[i] (Vt h i)','δ^[j] (Vt h i)').replace('(torsion_mem h) mt i','g.mv mt j')
 emit('PhysGd','import ShiftGd\n'+pre+'''
noncomputable def shifted (h : Ready u m) (r : Remaining) (i : K) (j : ℕ) : K :=
  if j=41 then Z h i else if 52≤j ∧ j<62 then δ^[j-52] (Vt h i) else symbolW0q h r j

theorem shifted_frame'''+body+end)
def slot(v):return names.index(S.Symbol(v))
def read(i):
 if i==0:return 'k h'
 if i==2:return 'realInclusion m.a'
 if i==3:return 'realInclusion m.b'
 if i==4:return 'realInclusion m.lam'
 if i in [6,7,8]:return 'realInclusion (r.p₂ '+str(i-6)+')'
 if i==41:return 'Z h i'
 if i>=52:return 'δ ('*(i-52)+'Vt h i'+')'*(i-52)
 if i>=42:return 'δ ('*(i-42)+'X h'+')'*(i-42)
 raise KeyError(i)
def fmt(t,style):
 if isinstance(t,ast.Constant):return f'(.lit {t.value})' if style==0 else f'(({t.value}:ℕ):K)' if style==1 else str(t.value)
 if isinstance(t,ast.Name):
  aux={'Aq':('(.div (.atom 2) (.pow (.atom 0) 2))','(A h)'),'Qq':('(.mul (.atom 2) (.atom 3))','(q68 h)')}
  if t.id in aux:return aux[t.id][int(style!=0)]
  i=slot(t.id)
  return f'(.atom {i})' if style==0 else f'({read(i)})' if style in [1,2] else 'u'+str(i)
 if isinstance(t,ast.UnaryOp):
  v=fmt(t.operand,style)
  return f'(.neg {v})' if style==0 else f'(-{v})'
 v=fmt(t.left,style)
 u=str(t.right.value) if isinstance(t.op,ast.Pow) else fmt(t.right,style)
 a0,b0={ast.Add:('add','+'),ast.Sub:('sub','-'),ast.Mult:('mul','*'),ast.Pow:('pow','^'),ast.Div:('div','/')}[type(t.op)]
 return f'(.{a0} {v} {u})' if style==0 else f'({v}{b0}{u})'
def form(x):return ast.parse(str(x),mode='eval').body
Aq,Qq=S.symbols('Aq Qq')
zr=[w]
rates=[(Aq,-2*x*Aq),(w,-w**2-Qq-2*Aq*V[0]),*zip(L,L[1:]),*zip(V,V[1:])]
def dj(p):return S.expand(sum(S.diff(p,r)*s for r,s in rates))
for jj in range(4):zr.append(dj(zr[-1]))
for jj in range(1,5):assert S.expand(ts[jj]-V[jj]-I*(zr[jj].xreplace({Aq:a/k**2,Qq:a*b})-L[jj]))==0
def deriv():
 F='import PhysGd\n'+pre
 for j in range(1,5):
  F+=f'''
theorem Origin.z{j} (f : Origin h O e i κ ι) :
    δ^[{j}] (Z h i) = {fmt(form(zr[j]),1)} := by
  rw [show δ^[{j}] (Z h i)=δ (δ^[{j-1}] (Z h i)) from rfl,{('f.z'+str(j-1)) if j>1 else 'Function.iterate_zero_apply'}]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Time0t.qzero,dA,f.dZ]
  ring
'''
 emit('DriftGd',F+end)
def lift():
 F='import DriftGd\nimport PairGd\n'+pre
 F+='''
noncomputable def corrW : Dual :=
  ⟨.atom 41,runCode (.neg (.div (.atom 2) (.pow (.atom 0) 2)))⟩

noncomputable def corr0 : Dual :=
  ⟨runCode (.add (.atom 52) (.div (.atom 4) (.lit 2))),runCode (.sub (.atom 41) (.atom 42))⟩
'''
 for j in range(1,5):
  F+=f'''
noncomputable def corr{j} : Dual :=
  ⟨.atom {52+j},runCode {fmt(form(zr[j]-L[j]),0)}⟩
'''
 F+='''
noncomputable def pull (n : ℕ) : Dual :=
  if n=41 then corrW else if n=52 then corr0 else if n=53 then corr1 else
  if n=54 then corr2 else if n=55 then corr3 else if n=56 then corr4 else Dual.lift (.atom n)

theorem Origin.vjets (f : Origin h O e i κ ι) (j : ℕ) :
    δ^[j+1] (torque h) =
      δ^[j+1] (Vt h i) + i*(δ^[j+1] (Z h i)-δ^[j+1] (X h)) := by
  induction j with
  | zero =>
    change δ (torque h) = δ (Vt h i) + i*(δ (Z h i)-δ (X h))
    have z : δ (realInclusion m.lam/2)=0 := by
      rw [show realInclusion m.lam/2=algebraMap ℂ K ((m.lam:ℂ)/2) from
        by rw [map_div₀,map_ofNat]; rfl, Derivation.map_algebraMap]
    unfold Vt
    rw [map_sub,map_sub,z,Derivation.leibniz,smul_eq_mul,smul_eq_mul,f.di,map_sub]
    ring
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih,map_add,map_sub,Derivation.leibniz,smul_eq_mul,f.di,mul_zero,add_zero] at ih ⊢
    rw [ih,map_add,Derivation.leibniz,f.di,smul_eq_mul,smul_eq_mul,map_sub]
    ring

theorem Origin.valid (f : Origin h O e i κ ι) (r : Remaining) (n : ℕ) (hn : n<57) :
    Dual.Valid (shifted h r i) i (symbolW0q h r n) (pull n) := by
  have c := pval_spec (shifted h r i) (basis_ne h r)
  by_cases p : n=41
  · subst n
    refine ⟨Z h i, -A h, Correct.atom _ 41,c _,?_⟩
    change W h = Z h i+i*(-A h)
    unfold Z
    ring
  by_cases b : n<52
  · rw [pull,if_neg p,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
    have a := Dual.real i (Correct.atom (shifted h r i) n)
    rw [show shifted h r i n=symbolW0q h r n by simp [shifted,p,show ¬52≤n by omega]] at a
    exact a
  interval_cases n
  · refine ⟨Vt h i+realInclusion m.lam/((2:ℕ):K),Z h i-X h,c _,c _,?_⟩
    change torque h = _ 
    rw [Nat.cast_ofNat,Vt]
    ring
'''
 for j in range(1,5):
  F+=f'''  · refine ⟨δ^[{j}] (Vt h i),{fmt(form(zr[j]-L[j]),1)},Correct.atom _ {52+j},c {fmt(form(zr[j]-L[j]),0)},?_⟩
    change δ^[{j}] (torque h) = _
    rw [f.vjets {j-1},f.z{j}]
    change δ^[{j}] (Vt h i) + i*(_-({read(j+42)})) = _
    ring
'''
 F=F.replace('Correct.atom _ 41,c _,','Correct.atom _ 41,c (.neg (.div (.atom 2) (.pow (.atom 0) 2))),').replace('Z h i-X h,c _,c _,','Z h i-X h,c (.add (.atom 52) (.div (.atom 4) (.lit 2))),c (.sub (.atom 41) (.atom 42)),')
 F=F.replace("simp only [Function.iterate_succ_apply',ih,map_add,map_sub,Derivation.leibniz,smul_eq_mul,f.di,mul_zero,add_zero] at ih ⊢","rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ (j+1),Function.iterate_succ_apply' _ (j+1),Function.iterate_succ_apply' _ (j+1)]")
 emit('PullGd',F+end)
if __name__=='__main__':phys();deriv();lift()
