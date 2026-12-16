import QSR.Release2.md.t2_reg
import QSR.AxisJerkCircle

/-! Two equivalent diagnostics for the smooth subclass satisfying (N). -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation Set Matrix

theorem smooth_N_killing_output_iff_circle {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) :
    (∃ (χ : Scalar) (U : Field), StrongQS Ω B p χ U ∧ Killing Ω U) ↔
    ∃ (a o : V) (R₂ : ℝ), a≠0 ∧ 0<R₂ ∧ ∀ x : V,
      (x∈closure Ω ∧ grad ψ x=0) ↔ a ⬝ᵥ (x-o)=0 ∧ (x-o) ⬝ᵥ (x-o)=R₂ := by
  constructor
  · rintro ⟨χ,U,out,kill⟩
    exact killing_output_axis_is_circle ho he hq out kill
  · rintro ⟨a,o,R₂,axis,rp,circle⟩
    exact circular_N_input_has_killing_output Ω B p ho he ⟨ψ,u,a,o,R₂,hq,axis,rp,circle,condition⟩

theorem smooth_N_killing_output_iff_axis_jerk_zero {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) :
    (∃ (χ : Scalar) (U : Field), StrongQS Ω B p χ U ∧ Killing Ω U) ↔
    ∀ x∈closure Ω, grad ψ x=0 → axisJerk B x=0 :=
  (smooth_N_killing_output_iff_circle ho he hq condition).trans
    (strongQS_axis_circle_iff_jerk_zero ho he hq)

#print axioms smooth_N_killing_output_iff_circle
#print axioms smooth_N_killing_output_iff_axis_jerk_zero
end QSR.Target
