import FinalStc
import FinalGh

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
open Bound0y Label0z FastGe
variable {r : Remaining}

structure Fixed (m : Mark Ω B Ψ) (r : Remaining) : Prop where
  diff : Bound0y.diff m r=1
  xi : Bound0y.tag m r= -10
  L : m.b*m.lam= -70/3
  q : r.p₂ 1=0
  M : Label0z.M m r=130/3
  F : 6*Label0z.F m r=7-3*m.b*r.K₀
  D : Label0z.D m r=0
  other : m.b*r.K₀-8*m.b*(r.f₃ 2-4*r.m₂ 2)/m.a=262

theorem chosen (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (s : StrongEnd h O) (st : Static0z.Static m r) : Fixed m r := by
  obtain ⟨d,x,l⟩ := (Strong0aa.rule rows ends O co s).2 st
  obtain ⟨q,j,v|v⟩ := st
  case inr => linarith [v.1]
  obtain ⟨_,f,m0⟩ := v
  rw [x,l] at m0
  norm_num at m0
  refine ⟨d,x,l,q,by linarith,f,j,?_⟩
  have a := CommonTD.atStrong r rows ends co s
  have b := Delay.hessian rows ends co s
  rw [x,m0] at a
  rw [x] at b
  have l0 : m.b*StrongRead.torsion m r=17/3 := by linarith
  have na := m.a_ne
  have nb : m.b≠0 := right_ne_zero_of_mul m.laws.elliptic.ne'
  have nt : 36*m.b*StrongRead.torsion m r=99*m.b*r.K₀-9*m.b*m.lam+
      216*Label0z.F m r+36*Label0z.M m r+
      72*m.b*(r.f₃ 2-4*r.m₂ 2)/m.a-((tag m r)^2+92*tag m r+280) := by
    unfold StrongRead.torsion Label0z.F Label0z.M
    field_simp
    ring
  rw [mul_assoc 36,l0,mul_assoc 9,l,m0,x] at nt
  linear_combination nt/9+4*f

noncomputable def labC (m : Mark Ω B Ψ) (r : Remaining) := (m.b:ℂ)*r.K₀
theorem Fixed.terms (a : Fixed m r) {w : ℂ} (sq : w^2= -(m.a:ℂ)*m.b) (nw : w≠0) :
    (m.b:ℂ)= -w^2/m.a ∧
    (m.lam:ℂ)=70*m.a/(3*w^2) ∧
    (r.K₀:ℂ)= -labC m r*m.a/w^2 ∧
    (r.p₂ 0:ℂ)= -53/3 ∧
    (r.p₂ 1:ℂ)=0 ∧
    (r.p₂ 2:ℂ)=56*(m.a:ℂ)^2/(3*w^2) ∧
    (r.m₂ 0:ℂ)=(130/3+labC m r+70/3)/2+r.m₂ 2*w^2/(m.a:ℂ)^2 ∧
    (r.f₃ 0:ℂ)=7/6-labC m r/2+3*((130/3+labC m r+70/3)/2)-
      (262-labC m r)/8+2*r.m₂ 2*w^2/(m.a:ℂ)^2 ∧
    (r.f₃ 1:ℂ)=3*r.m₂ 1-w^2*r.f₃ 3/(m.a:ℂ)^2 ∧
    (r.f₃ 2:ℂ)=4*r.m₂ 2+(262-labC m r)*(m.a:ℂ)^2/(8*w^2) := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have bw : (m.b:ℂ)= -w^2/m.a := by rw [sq];field_simp
  have l : (m.b:ℂ)*m.lam= -70/3 := by exact_mod_cast a.L
  have d : r.p₂ 0-m.b*r.p₂ 2/m.a=1 := a.diff
  have xi : 4*r.p₂ 0-2*m.b*r.p₂ 2/m.a-m.b*m.lam= -10 := a.xi
  rw [a.L] at xi
  have v : (m.b:ℂ)*r.p₂ 2/m.a= -56/3 := by
    exact_mod_cast (show m.b*r.p₂ 2/m.a= -56/3 by
      rw [show 2*m.b*r.p₂ 2/m.a=2*(m.b*r.p₂ 2/m.a) by ring] at xi
      linarith)
  have t : (r.p₂ 0:ℂ)= -53/3 := by
    rw [show 2*m.b*r.p₂ 2/m.a=2*(m.b*r.p₂ 2/m.a) by ring] at xi
    exact_mod_cast (show r.p₂ 0= -53/3 by linarith)
  have m0 : 2*(r.m₂ 0:ℂ)+2*r.m₂ 2*m.b/m.a-m.b*(r.K₀-m.lam:ℂ)=130/3 := by
    have h := congrArg Complex.ofReal a.M
    unfold Label0z.M at h
    push_cast at h;exact h
  have F : 6*((r.f₃ 0:ℂ)-r.f₃ 2*m.b/m.a-3*r.m₂ 0+3*r.m₂ 2*m.b/m.a)=7-3*labC m r := by
    have h := congrArg Complex.ofReal a.F
    unfold Label0z.F at h
    unfold labC
    push_cast at h
    simpa only [mul_assoc] using h
  have j : (r.f₃ 1:ℂ)-3*r.m₂ 1-m.b/(m.a:ℂ)*r.f₃ 3=0 := by
    have h := congrArg Complex.ofReal a.D
    unfold Label0z.D at h
    push_cast at h;exact h
  have o : labC m r-8*(m.b:ℂ)*(r.f₃ 2-4*r.m₂ 2:ℂ)/m.a=262 := by
    have h := congrArg Complex.ofReal a.other
    push_cast at h;exact h
  have mm : (r.m₂ 0:ℂ)=(130/3+labC m r+70/3)/2-r.m₂ 2*(m.b:ℂ)/m.a := by
    unfold labC;linear_combination m0/2-l/2
  have ff : (r.f₃ 0:ℂ)=7/6-labC m r/2+3*((130/3+labC m r+70/3)/2)-
      (262-labC m r)/8-2*r.m₂ 2*(m.b:ℂ)/m.a := by
    linear_combination F/6+3*mm-o/8
  refine ⟨bw,?_,?_,t,by rw [a.q,Complex.ofReal_zero],?_,?_,?_,?_,?_⟩
  · rw [bw] at l
    field_simp at l ⊢
    linear_combination l
  · unfold labC;rw [bw];field_simp
  · rw [bw] at v
    field_simp at v ⊢
    linear_combination v
  · rw [mm,bw];ring
  · rw [ff,bw];ring
  · rw [bw] at j;linear_combination j
  · rw [bw] at o
    field_simp at o ⊢
    linear_combination o

end QSR.Integration.Ord.AxisField.Lower.FastGi
