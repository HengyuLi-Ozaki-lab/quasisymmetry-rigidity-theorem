import Assembly93
/-! At the same pole a unit forcing bounds the inverse size of D.
The factors in the numerator are logarithmic jets in the original field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem bound94 (h : Ready u m) {O : ValuationSubring K} {η D : K}
    (g : Tangent69 h O η) (hd : D ∈ intrinsic h) (sx : Reduces O (η * X h) 0)
    {w : ResidueField O} (hw : Reduces O (W h) w)
    {c : ResidueField O} (nc : c ≠ 0)
    (force : Reduces O ((k h)⁻¹ ^ 4 * η * (2*δ (δ D) - 4*X h*δ D + 5*W h*δ D)) c) :
    D ≠ 0 ∧ η / ((k h)⁻¹ ^ 4 * D) ∈ O := by
  have nz := force.nonzero nc
  have nd : D ≠ 0 := by
    intro eq
    rw [eq] at nz
    simp only [map_zero,mul_zero,sub_zero,add_zero,ne_eq,not_true_eq_false] at nz
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have d₁ := g.log D hd
  have d₂ : η^2 * δ (δ D) / D ∈ O := g.jets D hd 2
  have num : 2*(η^2*δ (δ D)/D) - 4*(η*X h)*(η*δ D/D) + 5*(η*W h)*(η*δ D/D) ∈ O := by
    have two : (2:K) ∈ O := natCast_mem O.toSubring 2
    have four : (4:K) ∈ O := natCast_mem O.toSubring 4
    have five : (5:K) ∈ O := natCast_mem O.toSubring 5
    exact O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem two d₂)
      (O.toSubring.mul_mem (O.toSubring.mul_mem four (as_member sx)) d₁))
      (O.toSubring.mul_mem (O.toSubring.mul_mem five
        (O.toSubring.mul_mem (as_member g.tiny) (as_member hw))) d₁)
  refine ⟨nd,?_⟩
  have eq : η / ((k h)⁻¹ ^ 4 * D) =
      (2*(η^2*δ (δ D)/D) - 4*(η*X h)*(η*δ D/D) + 5*(η*W h)*(η*δ D/D)) /
      ((k h)⁻¹ ^ 4 * η * (2*δ (δ D) - 4*X h*δ D + 5*W h*δ D)) := by
    apply (eq_div_iff nz).mpr
    field_simp [nk,nd]
    ring
  rw [eq,div_eq_mul_inv]
  exact O.toSubring.mul_mem num (as_member (force.inv nc))

end QSR.Integration.Ord.AxisField.Lower
