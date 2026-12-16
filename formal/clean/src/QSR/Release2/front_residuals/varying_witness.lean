import QSR.Release2.front_residuals.constant_front
import QSR.Release2.ma.nondegenerate_input
import QSR.Release2.mb.commuting_physical

/-! The varying-strength hypothesis follows from (N) using the actual magnetic
flow on each regular flux surface. The Solov'ev input runs through the new
closed-domain theorem. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.FluxTransport QSR.CommutingFlows QSR.RotationVariation
open QSR.Rotation QSR.MagneticOrbit Matrix Set Filter
open scoped ContDiff Topology

/-- Nonzero magnetic derivative at one closed-surface point suffices. The entire
magnetic orbit stays on the same level including when the marked point is only
supplied in the closure. -/
theorem varying_levels_of_magnetic_marks {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (marks : ∀ x∈Ω,grad ψ x≠0 → ∃ z∈closure Ω, ψ z=ψ x ∧ act B (strength B) z≠0) :
    VaryingRegularLevels Ω B ψ := by
  intro x ix rx
  obtain ⟨z,hz,lz,changeZ⟩ := marks x ix rx
  obtain ⟨flow⟩ := strongQS_regular_surface_commuting_flows dom eq qs ix rx
  let b : {w∈closure Ω | ψ w=ψ x} := ⟨z,hz,lz⟩
  let γ := fun t : ℝ => (flow.magnetic t b : V)
  have base : γ 0=z := congrArg Subtype.val (flow.magnetic_zero b)
  have ode : HasDerivAt γ (B z) 0 := base ▸ flow.magnetic_ode b 0
  have sb := smoothAt_of_near eq.smoothB hz
  have sh : ContDiffAt ℝ ∞ (strength B) z :=
    (dotCLM.contDiff.contDiffAt.comp _ sb).clm_apply sb
  have sh0 : ContDiffAt ℝ ∞ (strength B) (γ 0) := base.symm ▸ sh
  have d : HasDerivAt (fun t => strength B (γ t)) (fderiv ℝ (strength B) (γ 0) (B z)) 0 :=
    (sh0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ode
  rw [base] at d
  by_contra! constant
  have e : (fun t => strength B (γ t))=fun _ => strength B x := funext fun t =>
    constant (γ t) (flow.magnetic t b).2.1 (flow.magnetic t b).2.2
  have h : HasDerivAt (fun t => strength B (γ t)) (act B (strength B) z) 0 := by
    exact d
  rw [e] at h
  exact changeZ (h.unique (hasDerivAt_const _ _))

theorem varying_levels_of_condition_N {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) : VaryingRegularLevels Ω B ψ := by
  apply varying_levels_of_magnetic_marks dom eq qs
  intro x hx rx
  obtain ⟨z,hz,lev,_,d⟩ := condition x hx rx
  exact ⟨z,hz,lev,d⟩

end QSR.FrontResidual

namespace QSR.ControlWitness
open QSR.Target QSR.FrontResidual

theorem solovev_varying_regular_levels : VaryingRegularLevels omega B psi :=
  varying_levels_of_condition_N witness_domain equilibrium strong_qs witness_condition_N

theorem solovev_varying_level_output : ClosedRotationOutput omega B p psi axisNormal 0 :=
  circular_output_of_varying_levels witness_domain equilibrium strong_qs axis_normal_nonzero
    zero_lt_one witness_circle solovev_varying_regular_levels

end QSR.ControlWitness
#print axioms QSR.FrontResidual.varying_levels_of_magnetic_marks
#print axioms QSR.FrontResidual.varying_levels_of_condition_N
#print axioms QSR.ControlWitness.solovev_varying_regular_levels
#print axioms QSR.ControlWitness.solovev_varying_level_output
