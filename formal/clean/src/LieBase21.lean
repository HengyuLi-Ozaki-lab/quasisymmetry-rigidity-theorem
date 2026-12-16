import BandTransport18

/-! The covector dual to the magnetic field in the unsigned physical frame. -/
noncomputable section
namespace QSR.DC
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TokamakMeridionalObstruction QSR.FrontCramer.Turn
open Set Filter Matrix
open scoped Topology ContDiff
open private grad_smooth from QSR.RankNecessity

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x : V}

theorem dualB_data (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    dualB u ψ x (fluxNormal ψ x) = 0 ∧ dualB u ψ x (B x) = 1 ∧ dualB u ψ x (u x) = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [fluxNormal,map_smul]
    have n : dualB u ψ x (grad ψ x) = 0 := by
      change (grad ψ x ⬝ᵥ grad ψ x)⁻¹ * ((u x ×₃ grad ψ x) ⬝ᵥ grad ψ x) = 0
      rw [dotProduct_comm (u x ×₃ grad ψ x),dot_cross_self,mul_zero]
    rw [n,smul_zero]
  · change (grad ψ x ⬝ᵥ grad ψ x)⁻¹ * ((u x ×₃ grad ψ x) ⬝ᵥ B x) = 1
    rw [dotProduct_comm (u x ×₃ grad ψ x),triple_product_permutation,triple_product_permutation,
      hq.crossEq x ix,inv_mul_cancel₀ (dotProduct_self_eq_zero.not.mpr reg)]
  · change (grad ψ x ⬝ᵥ grad ψ x)⁻¹ * ((u x ×₃ grad ψ x) ⬝ᵥ u x) = 0
    rw [dotProduct_comm (u x ×₃ grad ψ x),triple_product_permutation,dot_cross_self,mul_zero]

theorem dualB_smooth (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    ContDiffAt ℝ ∞ (dualB u ψ) x := by
  have sg := grad_smooth (smoothAt_of_near hq.flux.smoothFlux (subset_closure ix))
  have su := smoothAt_of_near hq.smoothU (subset_closure ix)
  have sc := (crossCLM.contDiff.contDiffAt.comp x su).clm_apply sg
  have norm := (dotCLM.contDiff.contDiffAt.comp x sg).clm_apply sg
  exact (norm.inv (dotProduct_self_eq_zero.not.mpr reg)).smul
    (dotCLM.contDiff.contDiffAt.comp x sc)

end QSR.DC
