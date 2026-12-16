import QSR.RegularProfile
import QSR.Current

/-! Physical transport identities for a magnetic field localized by its original flux. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Current Matrix Set Filter
open scoped Topology ContDiff

/-- The actual current is tangent to the original flux, including pressure plateaus. -/
theorem flux_current_tangent {Ω : Set V} {B : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    {x : V} (hx : x ∈ Ω) : fderiv ℝ ψ x (current B x) = 0 := by
  have force : current B x ×₃ B x = grad p x := hE.force x hx
  by_cases hp : fderiv ℝ p x = 0
  · have gz : grad p x = 0 := by funext i; simp [grad,hp]
    rw [gz] at force
    have eqn := congrArg (fun z : V => z ⬝ᵥ (B x ×₃ grad ψ x)) force
    simp only [cross_dot_cross,flux.fieldTangent x hx,mul_zero,zero_sub,zero_dotProduct,
      neg_eq_zero] at eqn
    rw [← eval_grad]
    exact (mul_eq_zero.mp eqn).resolve_right (dotProduct_self_eq_zero.not.mpr
      (hE.nonzero x (subset_closure hx)))
  · apply (pressure_kernel_eq_flux_kernel hΩ hE flux hx hp _).mp
    rw [← eval_grad,← force]
    exact dot_self_cross _ _

/-- Every local differentiable rescaling by the physical flux is both
solenoidal and commuting with the unscaled physical current. -/
theorem flux_scaled_transport {Ω : Set V} {B : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    {x : V} (hx : x ∈ Ω) (g : ℝ → ℝ) (hg : DifferentiableAt ℝ g (ψ x)) :
    let Y := fun y => g (ψ y) • B y
    (fieldJet Y x).trace = 0 ∧
      fderiv ℝ Y x (current B x) = fderiv ℝ (current B) x (Y x) := by
  let f := g ∘ ψ
  have hb := (smoothAt_of_near hE.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hψ := (smoothAt_of_near flux.smoothFlux (subset_closure hx)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ f x := hg.comp x hψ
  have fb : fderiv ℝ f x (B x) = 0 := by
    rw [show f = g ∘ ψ from rfl, fderiv_comp x hg hψ, ContinuousLinearMap.comp_apply,
      ← eval_grad ψ x,flux.fieldTangent x hx,map_zero]
  have fj : fderiv ℝ f x (current B x) = 0 := by
    rw [show f = g ∘ ψ from rfl, fderiv_comp x hg hψ, ContinuousLinearMap.comp_apply,
      flux_current_tangent hΩ hE flux hx,map_zero]
  change (fieldJet (fun y => f y • B y) x).trace = 0 ∧
    fderiv ℝ (fun y => f y • B y) x (current B x) = fderiv ℝ (current B) x (f x • B x)
  constructor
  · have eqn : (fieldJet (fun y => f y • B y) x).trace =
        fderiv ℝ f x (B x) + f x * (fieldJet B x).trace := by
      rw [← eval_grad]
      simp [Matrix.trace, Matrix.diag, fieldJet, grad, fderiv_smul hf hb, dotProduct,
        Fin.sum_univ_three]
      ring
    rw [eqn,fb,hE.divZero x hx,mul_zero,add_zero]
  · rw [fderiv_smul hf hb, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, fj, zero_smul, add_zero, map_smul,
      equilibrium_current_commutes hΩ hE hx]

#print axioms flux_current_tangent
#print axioms flux_scaled_transport
end QSR.Target
