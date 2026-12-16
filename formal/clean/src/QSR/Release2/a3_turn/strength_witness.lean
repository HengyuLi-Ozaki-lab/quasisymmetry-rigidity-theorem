import QSR.Release2.a3_turn.remaining_boundary
import QSR.Release2.front_residuals.varying_witness

/-! Instantiate the full closed-domain theorem with the physical Solov'ev
equilibrium. Its variable strength already occurs at transverse order zero. -/
noncomputable section
namespace QSR.ControlWitness
open QSR.LocalJet QSR.Target QSR.FrontResidual QSR.FrontCramer QSR.GradedFront
open Set

theorem solovev_strength_or_patch_output : ClosedRotationOutput omega B p psi axisNormal 0 := by
  apply circular_output_of_strength_or_patch witness_domain equilibrium strong_qs axis_normal_nonzero
    zero_lt_one witness_circle
  intro w iw reg
  obtain ⟨y,hy,lev,diff⟩ := solovev_varying_regular_levels w iw reg
  exact Or.inl ⟨0,fun c => diff (c y ⟨hy,lev⟩)⟩

theorem solovev_outer_obligation :
    ∀ α w, LowerSide omega B psi axisNormal 0 α w → finiteC omega B u psi w →
      flatH omega B psi w → outerActive omega B psi α w → symmetrySet B psi axisNormal 0∈nhds w := by
  apply (finite_type_iff_outer_active_flat witness_domain equilibrium strong_qs axis_normal_nonzero
    zero_lt_one witness_circle ?_).mp solovev_strength_or_patch_output
  intro w iw reg
  obtain ⟨z,hz,l,c,h⟩ := witness_condition_N w iw reg
  exact Or.inl ⟨z,⟨hz,l⟩,c,h⟩

#print axioms solovev_strength_or_patch_output
#print axioms solovev_outer_obligation
end QSR.ControlWitness
