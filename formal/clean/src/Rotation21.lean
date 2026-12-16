import BandTransport18

/-! Normal rotation drift in the original, unoriented flux. The only
normalizing denominator in the algebra is the squared flux gradient.
In particular, C is permitted to vanish. -/
noncomputable section
namespace QSR.DC
open QSR.Target QSR.LocalJet QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TransverseFlux QSR.TokamakMeridionalObstruction
open QSR.RotationCurl Matrix Filter Set
open scoped Topology ContDiff
open private derivative_on_level from QSR.RegularFluxRotation

private theorem normal_algebra (b u F W Z : V) (eq : F = b ×₃ u) (nz : F ⬝ᵥ F ≠ 0) :
    (b ⬝ᵥ u) * ((F ⬝ᵥ F)⁻¹ * (F ⬝ᵥ (W ×₃ u + b ×₃ Z))) =
      (b ⬝ᵥ u) * ((F ⬝ᵥ F)⁻¹ * ((u ×₃ F) ⬝ᵥ W)) -
      (b ⬝ᵥ b) * ((F ⬝ᵥ F)⁻¹ * ((u ×₃ F) ⬝ᵥ Z)) + b ⬝ᵥ Z := by
  have perm (v : V) : (u ×₃ F) ⬝ᵥ v = F ⬝ᵥ (v ×₃ u) := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation]
  have id : (b ⬝ᵥ u) * (F ⬝ᵥ (W ×₃ u + b ×₃ Z)) =
      (b ⬝ᵥ u) * ((u ×₃ F) ⬝ᵥ W) - (b ⬝ᵥ b) * ((u ×₃ F) ⬝ᵥ Z) +
      (F ⬝ᵥ F) * (b ⬝ᵥ Z) := by
    rw [dotProduct_add,perm,perm,eq]
    simp only [cross_dot_cross,dotProduct_comm u b]
    ring
  linear_combination (F ⬝ᵥ F)⁻¹ * id + (b ⬝ᵥ Z) * inv_mul_cancel₀ nz

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0)
include ho he hq ix reg

theorem rotation_pair_normal (X : Target.Field) :
    act X (pairing B u) x = act (fluxNormal ψ) (pairing B u) x * act X ψ x := by
  have hp := smoothAt_of_near hq.flux.smoothFlux (subset_closure ix)
  have dc : DifferentiableAt ℝ (pairing B u) x :=
    (dotCLM.differentiableAt.comp x
      ((smoothAt_of_near he.smoothB (subset_closure ix)).differentiableAt (by simp))).clm_apply
      ((smoothAt_of_near hq.smoothU (subset_closure ix)).differentiableAt (by simp))
  have n : fderiv ℝ ψ x ≠ 0 := by
    intro h
    exact reg (funext fun i => by simp [grad,h])
  have tg : fderiv ℝ ψ x (X x - act X ψ x • fluxNormal ψ x) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,
      show fderiv ℝ ψ x (fluxNormal ψ x) = 1 from first_normal_flux reg,mul_one]
    exact sub_self _
  have c := derivative_on_level (f:=fun y => pairing B u y - pairing B u x)
    (hp.hasStrictFDerivAt (by simp)) n (dc.sub_const _) (by
      filter_upwards [ho.isOpen.mem_nhds ix] with y hy eq
      exact sub_eq_zero.mpr (strongQS_regular_level_pairing ho he hq ix reg y (subset_closure hy) eq)) tg
  rw [fderiv_sub_const,map_sub,map_smul,smul_eq_mul] at c
  exact (sub_eq_zero.mp c).trans (mul_comm ..)

omit reg in
theorem rotation_flux_grad (a o : V) :
    grad (act (K a o) ψ) x =
      QSR.RotationVariation.variation (K a o) B x ×₃ u x +
      B x ×₃ QSR.RotationVariation.variation (K a o) u x := by
  have h : grad ψ =ᶠ[𝓝 x] fun y => B y ×₃ u y := by
    filter_upwards [ho.isOpen.mem_nhds ix] with y hy using (hq.crossEq y hy).symm
  have hp : ContDiffAt ℝ 2 ψ x := (smoothAt_of_near hq.flux.smoothFlux
    (subset_closure ix)).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  rw [←rotation_grad hp, ←variation_cross
    ((smoothAt_of_near he.smoothB (subset_closure ix)).differentiableAt (by simp))
    ((smoothAt_of_near hq.smoothU (subset_closure ix)).differentiableAt (by simp))]
  unfold QSR.RotationVariation.variation
  rw [h.fderiv_eq,h.eq_of_nhds]

omit ho reg in
theorem rotation_dot (a o : V) :
    act (K a o) (pairing B u) x = u x ⬝ᵥ QSR.RotationVariation.variation (K a o) B x +
      B x ⬝ᵥ QSR.RotationVariation.variation (K a o) u x := by
  have dk : fderiv ℝ (K a o) x = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  have skew (b v : V) : v ⬝ᵥ crossCLM a b + b ⬝ᵥ crossCLM a v = 0 := by
    change v ⬝ᵥ (a ×₃ b) + b ⬝ᵥ (a ×₃ v) = 0
    simp [cross_apply,dotProduct,Fin.sum_univ_three]
    ring
  change fderiv ℝ (fun y => dotCLM (B y) (u y)) x (K a o x) = _
  rw [dotCLM.fderiv_of_bilinear
    ((smoothAt_of_near he.smoothB (subset_closure ix)).differentiableAt (by simp))
    ((smoothAt_of_near hq.smoothU (subset_closure ix)).differentiableAt (by simp))]
  change B x ⬝ᵥ fderiv ℝ u x (K a o x) + fderiv ℝ B x (K a o x) ⬝ᵥ u x = _
  simp only [QSR.RotationVariation.variation,dk,dotProduct_sub]
  rw [dotProduct_comm (fderiv ℝ B x (K a o x))]
  linear_combination skew (B x) (u x)

theorem rotation_normal_raw (a o : V) :
    pairing B u x * act (fluxNormal ψ) (act (K a o) ψ) x =
    pairing B u x * dualB u ψ x (QSR.RotationVariation.variation (K a o) B x) -
    u x ⬝ᵥ QSR.RotationVariation.variation (K a o) B x -
    strength B x * dualB u ψ x (QSR.RotationVariation.variation (K a o) u x) +
    act (fluxNormal ψ) (pairing B u) x * act (K a o) ψ x := by
  rw [←rotation_pair_normal ho he hq ix reg (K a o),rotation_dot he hq ix a o]
  rw [show act (fluxNormal ψ) (act (K a o) ψ) x =
      fluxNormal ψ x ⬝ᵥ grad (act (K a o) ψ) x from (eval_grad ..).symm,
    rotation_flux_grad ho he hq ix a o,fluxNormal,smul_dotProduct,smul_eq_mul]
  rw [show ∀ a b c d : ℝ, a - b - c + (b + d) = a - c + d by intros; ring]
  exact normal_algebra (B x) (u x) (grad ψ x) _ _ (hq.crossEq x ix).symm
    (dotProduct_self_eq_zero.not.mpr reg)

theorem rotation_normal (a o : V) :
    pairing B u x * act (fluxNormal ψ) (act (K a o) ψ) x =
    pairing B u x * dualB u ψ x (corrected (K a o) B p x) -
    u x ⬝ᵥ corrected (K a o) B p x -
    strength B x * dualB u ψ x (QSR.RotationVariation.variation (K a o) u x) +
    act (fluxNormal ψ) (pairing B u) x * act (K a o) ψ x := by
  have test : dualB u ψ x (B x) = 1 := by
    change (grad ψ x ⬝ᵥ grad ψ x)⁻¹ * ((u x ×₃ grad ψ x) ⬝ᵥ B x) = 1
    rw [dotProduct_comm (u x ×₃ grad ψ x),triple_product_permutation,
      triple_product_permutation,hq.crossEq x ix,inv_mul_cancel₀ (dotProduct_self_eq_zero.not.mpr reg)]
  rw [rotation_normal_raw ho he hq ix reg a o,corrected,map_add,map_smul,
    dotProduct_add,dotProduct_smul,test,smul_eq_mul,smul_eq_mul,dotProduct_comm (u x) (B x),pairing]
  ring

end QSR.DC
