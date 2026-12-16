import ProjectionW2
import ResultW2
import QuarticW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

private theorem evaluateW2 {F : Type} [Field F] [CharZero F] (t a b w l j7 j8 v p : F) :
    let q := (2-3*p)*p
    let Q := (2-6*p)*q
    motionGW2 t a b w l j7 j8 v p p q q Q Q =
      48*(a^2+(t*v)^2)*(a^2*(4*p^4-p^3+22*p-8)+(t*v)^2*(16*p^2-14*p+8)) := by
  intro q Q
  unfold motionGW2 polyGW2 valG0W2 valG1W2 valG2W2 valG3W2 valG4W2 valG5W2 valG6W2 valG7W2 Q q
  ring

theorem fixedW2 (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    {w v t p c q e : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (f : FaceW2 h O co v t p c q e) (nn : (putConstant co (m.a:ℂ))^2+(t*v)^2 ≠ 0)
    (dir : c=p) : q=0 ∧ e=0 ∧ AllowedW2 (putConstant co (m.a:ℂ)) (t*v) p c := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨eq,rate⟩ := straightW2 h g f nn dir
  subst c e
  have two : Pair74 h O (X h)⁻¹ 1 2 0 := by
    simpa only [map_ofNat] using (Pair74.cst (h:=h) (η:=(X h)⁻¹) co 2)
  have dr : Pair74 h O (X h)⁻¹ 1 q ((2-6*p)*q) := by
    have j := (two.add (negPair74 (f.dp.num 3))).times f.dp
    simp only [Nat.cast_ofNat] at j
    convert j using 1
    · linear_combination rate
    · ring
  have gg := (projectedW2 h r rows co st g hw hu f dr dr).2
  rw [rate,evaluateW2] at gg
  have poly := (mul_eq_zero.mp gg).resolve_left (mul_ne_zero (by norm_num) nn)
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have z : Pair74 h O (X h)⁻¹ 1 (t*v) 0 := by simpa using f.dz
  have q0 := quarticW2 co g na f.dp z (Pair74.cst co (m.a:ℂ)) poly
  exact ⟨q0,q0,restrictionW2 h r rows co st g hw hu f nn q0 q0⟩

def MotionW2 (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ ConditionW2 h O co v t p c q e ∧
    Pair74 h O (X h)⁻¹ 1 q Q ∧ Pair74 h O (X h)⁻¹ 1 e E ∧
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let l := putConstant co (m.lam:ℂ)
    let j7 := putConstant co (r.p₂ 1:ℂ)
    let j8 := putConstant co (r.p₂ 2:ℂ)
    motionHW2 t a b w v p c q e Q E=0 ∧
    motionGW2 t a b w l j7 j8 v p c q e Q E=0 ∧
    (a^2+(t*v)^2 ≠ 0 → c=p → q=0 ∧ e=0 ∧ AllowedW2 a (t*v) p c)

theorem motionW2 (r : Remaining) (rows : FieldRows h r) (m₀ : MeasuredW2 h) :
    MotionW2 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,g,st,hw,hu,ind,f⟩ := m₀
  obtain ⟨Q,dq⟩ := pairNextW2 h g f.1.dp
  obtain ⟨E,de⟩ := pairNextW2 h g f.1.dc
  obtain ⟨hh,gg⟩ := projectedW2 h r rows co st g hw hu f.1 dq de
  exact ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,dq,de,hh,gg,
    fixedW2 h r rows co st g hw hu f.1⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_motionW2 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ MotionW2 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_flowW2 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,motionW2 h r rows s⟩

end QSR.Integration
