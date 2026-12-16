import Exclude74
import Limit73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem no_slow74 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w v : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      AlgebraicIndependent ℂ ![w,v])
    (slow : Reduces O ((k h)⁻¹^2 / η) 0 → Slow72 h O η ∧ Narrow73 h O η)
    (sm : Reduces O ((k h)⁻¹^2 / η) 0) : False := by
  obtain ⟨⟨x,y,d,e,hx,hy,hd,he,nz,rfl,rfl⟩,s4,y0,_⟩ := slow sm
  have zy := hy.unique y0
  subst y
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at hd he
  have nx := nz.resolve_right (not_not.mpr rfl)
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ ![w,v] := ind
  have nonzero {z : ResidueField O} (tr : Transcendental ℂ z) : z ≠ 0 := by
    intro e
    rw [e] at tr
    exact tr isAlgebraic_zero
  have nw : w ≠ 0 := nonzero (hi.transcendental 0)
  have nv : v ≠ 0 := nonzero (hi.transcendental 1)
  by_cases p : (k h)⁻¹/η ∈ O
  · have a : Reduces O (η/η) 1 := by rw [div_self g.ne];exact Reduces.one O
    exact exclude74 h r co st g hw hu hx hy hd he a (Reduces.self (⟨_,p⟩ : O))
      rows sm s4 nx nw nv ind (.inl rfl)
  · have p' := (O.mem_or_inv_mem _).resolve_left p
    rw [inv_div] at p'
    have b : Reduces O ((k h)⁻¹/(k h)⁻¹) 1 := by
      have nk : (k h)⁻¹ ≠ 0 := inv_ne_zero (inc_ne (curvature_nonzero h))
      rw [div_self nk]
      exact Reduces.one O
    exact exclude74 h r co st g hw hu hx hy hd he (Reduces.self (⟨_,p'⟩ : O)) b
      rows sm s4 nx nw nv ind (.inr rfl)

def Quadratic74 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η) ∧ η / (k h)⁻¹^2 ∈ O

theorem measured_quadratic74 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Quadratic74 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq,fast,slow⟩ := measured_reduced73 h r rows f mf rank
  refine ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq,fast,?_⟩
  by_contra pole
  obtain ⟨z,one,_,a⟩ := pole_inverse pole
  have hz := eq_inv_of_mul_eq_one_left one
  rw [inv_div] at hz
  exact no_slow74 h r rows co st g hw hu i slow ⟨z,hz,a⟩

end QSR.Integration.Ord.AxisField.Lower
