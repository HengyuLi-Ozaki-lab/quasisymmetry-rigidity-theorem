import Stage84
import Check84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K} {l j D : ℕ}

/-- The two pairs through order five stay in the original valuation ring.
This applies at finite speed and at infinity. -/
theorem bounded84 (rows : FieldRows h r)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (nx : X h ≠ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (s : Speed83 h O η τ) :
    Reduces O (vt83 h 0) 0 ∧ ∀ i, i≤5 → PairBound84 h O τ i := by
  have sl := slots70 h r co st g hw hu 23 (by decide)
  change (k h)⁻¹^0 * η^0 * δ^[1] (Third.j h) ∈ O at sl
  rw [pow_zero,pow_zero,one_mul,one_mul] at sl
  have w : δ^[1] (W h) ∈ O := by
    rw [← scaled_rates68 h 1]
    exact O.toSubring.mul_mem (co _) sl
  have sy := s.bs.mul (Reduces.self (⟨_,w⟩ : O))
  rw [zero_mul] at sy
  exact ⟨sy,jet_bounds84 h r rows co st nx g hw hu s sy
    support84P support84G support84D support84H support84M support84N support84L support84T⟩

theorem measured_bounds84 (rows : FieldRows h r) (sel : Selected80 h 3) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η τ : K),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 3 ∧
      Speed83 h O η τ ∧ Reduces O (vt83 h 0) 0 ∧ ∀ i, i≤5 → PairBound84 h O τ i := by
  obtain ⟨O,co,w,v,η,τ,st,hw,hu,ind,g,vert,nx,sm,fast,s⟩ := measured_scale83 h sel
  exact ⟨O,co,w,v,η,τ,st,hw,hu,ind,g,vert,nx,sm,fast,s,
    bounded84 h r rows co st nx g (as_member hw) (as_member hu) s⟩

end QSR.Integration.Ord.AxisField.Lower
