import FlowData24

/-! Subtract a flux profile without changing the derivative along the
actual magnetic field. Only local profile smoothness is needed. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation QSR.FluxTransport Set
open scoped ContDiff

def offset (B : Target.Field) (p ψ : Scalar) (f : ℝ → ℝ) : Scalar :=
  fun x => totalPressure p B x - f (ψ x)

variable {Ω : Set V} {B : Target.Field} {p ψ : Scalar} {f : ℝ → ℝ} {x : V}
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer

theorem offset_smooth (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (ix : x ∈ Ω) (sf : ContDiffAt ℝ ∞ f (ψ x)) :
    ContDiffAt ℝ ∞ (offset B p ψ f) x :=
  (total_smooth he ix).sub (sf.comp x (smoothAt_of_near hf.smoothFlux (subset_closure ix)))

theorem offset_B (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (ix : x ∈ Ω) (sf : ContDiffAt ℝ ∞ f (ψ x)) :
    act B (offset B p ψ f) x = g B p x := by
  have dt := (total_smooth he ix).differentiableAt (by simp)
  have dψ := (smoothAt_of_near hf.smoothFlux (subset_closure ix)).differentiableAt (by simp)
  have df := sf.differentiableAt (by simp)
  change fderiv ℝ (fun y => totalPressure p B y - (f ∘ ψ) y) x (B x) =
    fderiv ℝ (totalPressure p B) x (B x)
  rw [fderiv_sub dt (df.comp x dψ),fderiv_comp x df dψ,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ← eval_grad ψ,hf.fieldTangent x ix,map_zero,sub_zero]

end QSR.DC.Rate
