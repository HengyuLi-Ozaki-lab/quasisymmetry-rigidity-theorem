import QSR.ControlWitnessDomain
import QSR.TokamakMeridionalObstruction

/-! Tangency for every local defining function, including unrelated charts. -/
noncomputable section
namespace QSR.ControlWitness
open QSR.Target QSR.LocalJet Set Filter
open scoped Topology ContDiff
open private constrained_deriv_zero from QSR.TokamakMeridionalObstruction

theorem witness_tangent {x b : V} (hx : x∈frontier omega) (h : fderiv ℝ psi x b=0)
    (ρ : Scalar) (hd : DefinesBoundary omega x ρ) : fderiv ℝ ρ x b=0 := by
  obtain ⟨zero,_,U,op,ins,sm,side⟩ := hd
  have regular := witness_frontier_regular x hx
  have ps : ContDiff ℝ ∞ psi := by unfold psi q; simp only [div_eq_mul_inv]; fun_prop
  have level : psi x=1/16 := by simpa only [omega_frontier,mem_setOf_eq] using hx
  apply constrained_deriv_zero (sm.contDiffAt (op.mem_nhds ins)) ps.contDiffAt regular h
  change ∀ᶠ y in 𝓝[{y : V | psi y=psi x}] x, ρ x≤ρ y
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds ins)] with y ly hy
  rw [zero]
  apply le_of_not_gt
  intro neg
  have within : psi y<1/16 := (side y hy).mpr neg
  have equal : psi y=psi x := ly
  linarith only [within,equal,level]

#print axioms witness_tangent
end QSR.ControlWitness
