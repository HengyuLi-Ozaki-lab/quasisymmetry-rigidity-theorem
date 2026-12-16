import Bridge88
import Check88
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K}

theorem bounded_six88 (rows : FieldRows h r)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (nx : X h ≠ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (s : Speed83 h O η τ) (sy : Reduces O (vt83 h 0) 0)
    (prior : ∀ i, i≤5 → PairBound84 h O τ i) :
    ∀ i, i≤6 → PairBound84 h O τ i := by
  intro i hi
  by_cases lt : i ≤ 5
  · exact prior _ lt
  obtain rfl : i=6 := by omega
  by_contra fail
  obtain ⟨γ,sm,a,b,_,_,bad⟩ := spike84 (R:=O)
    (τ^6*hz83 h 6) (τ^6*vt83 h 6) (τ^6*hz83 h 6) (τ^6*vt83 h 6)
    (fun e => fail ⟨e.1,e.2.1⟩)
  simp only [← mul_assoc] at a b bad
  have sl := cap88 h r co st g hw hu prior sy (γ:=γ) ⟨a,b⟩
  obtain ⟨pz,hz,_⟩ := rows84 h r rows
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  have z := vanish_six88 h r co st nx s sm sl
    (term:=P81.der.der.der.der) (by simp only [der,pz,map_zero]) support88U
  have w := vanish_six88 h r co st nx s sm sl
    (term:=H81.der.der.der) (by simp only [der,hz,map_zero]) support88V
  exact bad ⟨z,w,z,w⟩

theorem measured_six88 (rows : FieldRows h r) (sel : Selected80 h 3) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 3 ∧
      Speed83 h O η (eps83 h) ∧ Reduces O (vt83 h 0) 0 ∧
      ∀ i, i≤6 → PairBound84 h O (eps83 h) i := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,fast,s,sy,bd⟩ := measured_finite86 h r rows sel
  exact ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,fast,s,sy,
    bounded_six88 h r rows co st nx g (as_member hw) (as_member hu) s sy bd⟩

end QSR.Integration.Ord.AxisField.Lower
