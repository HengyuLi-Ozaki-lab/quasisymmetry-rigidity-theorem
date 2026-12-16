import RowsW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 55000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

def AllowedW2 {F : Type} [Field F] (a z p c : F) : Prop :=
  (p=0 ∧ c=0 ∧ z^2=a^2) ∨ (3*p=2 ∧ 3*c=2 ∧ 145*a^2+117*z^2=0)

private theorem hFirstW2 {F : Type} [Field F] [CharZero F] (t a b w v : F) :
    statHW2 t a b w v 0 1=72*a^2*(t*v) := by
  unfold statHW2 polyHW2 valH0W2 valH1W2 valH2W2 valH3W2
  ring

private theorem hOtherW2 {F : Type} [Field F] [CharZero F] (t a b w v : F) :
    statHW2 t a b w v (2/3) 0= -(320/3)*a^2*(t*v) := by
  unfold statHW2 polyHW2 valH0W2 valH1W2 valH2W2 valH3W2
  ring

private theorem gFirstW2 {F : Type} [Field F] [CharZero F] (t a b w l j7 j8 v : F) :
    statGW2 t a b w l j7 j8 v 0 0=384*(a^2+(t*v)^2)*((t*v)^2-a^2) := by
  unfold statGW2 polyGW2 valG0W2 valG1W2 valG2W2 valG3W2 valG4W2 valG5W2 valG6W2 valG7W2
  ring

private theorem gOtherW2 {F : Type} [Field F] [CharZero F] (t a b w l j7 j8 v : F) :
    statGW2 t a b w l j7 j8 v (2/3) (2/3)=(64/27)*(a^2+(t*v)^2)*(145*a^2+117*(t*v)^2) := by
  unfold statGW2 polyGW2 valG0W2 valG1W2 valG2W2 valG3W2 valG4W2 valG5W2 valG6W2 valG7W2
  ring

private theorem forceW2 {F : Type} [Field F] [CharZero F] {t a b w l j7 j8 v p c : F}
    (na : a ≠ 0) (nz : t*v ≠ 0) (nn : a^2+(t*v)^2 ≠ 0)
    (opt : (p=0 ∧ (c=0 ∨ c=1)) ∨ (3*p=2 ∧ (c=0 ∨ 3*c=2)))
    (hh : statHW2 t a b w v p c=0) (gg : statGW2 t a b w l j7 j8 v p c=0) :
    AllowedW2 a (t*v) p c := by
  rcases opt with ⟨rfl,hc|hc⟩|⟨hp,hc|hc⟩
  · rw [hc,gFirstW2] at gg
    exact .inl ⟨rfl,hc,sub_eq_zero.mp ((mul_eq_zero.mp gg).resolve_left
      (mul_ne_zero (by norm_num) nn))⟩
  · rw [hc,hFirstW2] at hh
    exact False.elim ((mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nz) hh)
  · have p2 : p=2/3 := by linear_combination hp/3
    rw [p2,hc,hOtherW2] at hh
    exact False.elim ((mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nz) hh)
  · have p2 : p=2/3 := by linear_combination hp/3
    have c2 : c=2/3 := by linear_combination hc/3
    rw [p2,c2,gOtherW2] at gg
    exact .inr ⟨hp,hc,(mul_eq_zero.mp gg).resolve_left (mul_ne_zero (by norm_num) nn)⟩

theorem restrictionW2 (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    {w v t p c q e : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (f : FaceW2 h O co v t p c q e) (nn : (putConstant co (m.a:ℂ))^2+(t*v)^2 ≠ 0)
    (q0 : q=0) (e0 : e=0) : AllowedW2 (putConstant co (m.a:ℂ)) (t*v) p c := by
  letI : CharZero (ResidueField O) := co.characteristic
  have opt := staticW2 h g f nn q0 e0
  subst q e
  obtain ⟨hh,gg⟩ := rowsW2 h r rows co st g hw hu f
  exact forceW2 ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
    (mul_ne_zero f.nt f.nv) nn opt hh gg

def RefinedW2 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ ConditionW2 h O co v t p c q e ∧
    ((putConstant co (m.a:ℂ))^2+(t*v)^2 ≠ 0 → q=0 → e=0 →
      AllowedW2 (putConstant co (m.a:ℂ)) (t*v) p c)

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_staticW2 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ RefinedW2 h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,O,co,w,v,t,b,c,q,e,g,st,hw,hu,ind,f⟩ :=
    witness_flowW2 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,O,co,w,v,t,b,c,q,e,g,st,hw,hu,ind,f,
    restrictionW2 h r rows co st g hw hu f.1⟩

end QSR.Integration
