import QSR.AxisStrength
import QSR.RankNecessity

/-! Recover the Morse–Bott axis of any strong-QS witness from the physical field. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped Topology ContDiff

theorem common_normal {b p q v : V}
    (hp : v ⬝ᵥ p = 0) (hq : v ⬝ᵥ q = 0) :
    (b ⬝ᵥ (p ×₃ q)) • v = (v ⬝ᵥ b) • (p ×₃ q) := by
  have expansion : (b ⬝ᵥ (p ×₃ q)) • v =
      (v ⬝ᵥ b) • (p ×₃ q) + (v ⬝ᵥ p) • (q ×₃ b) + (v ⬝ᵥ q) • (b ×₃ p) := by
    funext i
    fin_cases i <;> simp [dotProduct, cross_apply, Fin.sum_univ_three] <;> ring
  simpa only [hp, hq, zero_smul, add_zero] using expansion

/-- This polynomial reconstruction identity extends across the boundary and the
rank-drop set. Both sides use the true magnetic field and the original flux. -/
theorem strongQS_flux_observation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) :
    delta B x • grad ψ x = (u x ⬝ᵥ B x) • (B x ×₃ numerator B x) := by
  have inside (y : V) (hy : y ∈ Ω) :
      delta B y • grad ψ y = (u y ⬝ᵥ B y) • (B y ×₃ numerator B y) := by
    obtain ⟨hh, hg, _⟩ := generator_invariants hΩ hE hQ hy
    have eqn : delta B y • u y = (u y ⬝ᵥ B y) • numerator B y :=
      common_normal ((eval_grad _ _ _).trans hh) ((eval_grad _ _ _).trans hg)
    simpa only [map_smul, hQ.crossEq y hy] using congrArg (crossProduct (B y)) eqn
  have hb := smoothAt_of_near hE.smoothB hx
  have hu := smoothAt_of_near hQ.smoothU hx
  have hf := smoothAt_of_near hQ.flux.smoothFlux hx
  have hf' : ContinuousAt (grad ψ) x := coordGradient.continuous.continuousAt.comp
    (hf.fderiv_right (m := ∞) (by simp)).continuousAt
  obtain ⟨_, _, _, hn, hd⟩ := data_smooth hb
  have left := hd.continuousAt.smul hf'
  have right := (((dotCLM.contDiff.contDiffAt.comp x hu).clm_apply hb).smul
    ((crossCLM.contDiff.contDiffAt.comp x hb).clm_apply hn)).continuousAt
  exact tendsto_nhds_unique_of_frequently_eq left right
    ((mem_closure_iff_frequently.mp hx).mono fun y hy => inside y hy)

/-- All critical points in the closure are identified using only derivatives
of B. This formula excludes spurious boundary or regular-surface solutions. -/
theorem strongQS_intrinsic_axis {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) :
    grad ψ x = 0 ↔ delta B x ≠ 0 ∧ alongB B x = 0 ∧ secondAlong B x = 0 := by
  constructor
  · intro hz
    obtain ⟨γ, _, hin, crit, _⟩ := hQ.flux.axis
    have hm := hin ((crit x hx).mp hz)
    obtain ⟨c, _, cn, _, geometry⟩ := strongQS_axis_geometry hΩ hE hQ
    have par := (geometry x hx hz).1
    obtain ⟨hh, hg, _⟩ := generator_invariants hΩ hE hQ hm
    rw [par, map_smul, smul_eq_mul] at hh hg
    exact ⟨strongQS_axis_rank hΩ hE hQ hx hz,
      (mul_eq_zero.mp hh).resolve_left cn, (mul_eq_zero.mp hg).resolve_left cn⟩
  · rintro ⟨hd, hg, hk⟩
    have bn : delta B x • B x = (B x ⬝ᵥ B x) • numerator B x :=
      common_normal ((eval_grad _ _ _).trans hg) ((eval_grad _ _ _).trans hk)
    have bn' := congrArg (crossProduct (B x)) bn
    have bb := dotProduct_self_eq_zero.not.mpr (hE.nonzero _ hx)
    have bc : B x ×₃ numerator B x = 0 := by
      simpa [map_smul, bb] using bn'.symm
    have obs := strongQS_flux_observation hΩ hE hQ hx
    simpa [bc, hd] using obs

/-- The two existential witnesses in the rigidity conjecture must share the
same magnetic axis throughout the original closed domain. -/
theorem strongQS_common_axis {Ω : Set V} {B u v : Field} {p ψ χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hQ' : StrongQS Ω B p χ v) :
    {x ∈ closure Ω | grad ψ x = 0} = {x ∈ closure Ω | grad χ x = 0} := by
  ext x
  constructor <;> rintro ⟨hx, hz⟩
  · exact ⟨hx, (strongQS_intrinsic_axis hΩ hE hQ' hx).mpr
      ((strongQS_intrinsic_axis hΩ hE hQ hx).mp hz)⟩
  · exact ⟨hx, (strongQS_intrinsic_axis hΩ hE hQ hx).mpr
      ((strongQS_intrinsic_axis hΩ hE hQ' hx).mp hz)⟩

/-- A single current zero on the input axis excludes every possible Killing
output, even if the equilibrium has current elsewhere. -/
theorem axis_current_zero_refutes_ConjectureA {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) (hj : curl (fieldJet B x) = 0) :
    ¬ ConjectureA := by
  intro rigidity
  obtain ⟨χ, v, hQ', hK⟩ := rigidity Ω B p hΩ hE ⟨ψ,u,hQ⟩
  have critical := (strongQS_intrinsic_axis hΩ hE hQ' hx).mpr
    ((strongQS_intrinsic_axis hΩ hE hQ hx).mp hz)
  exact killing_current_at_every_axis_point hΩ hE hQ' hK hx critical hj

#print axioms strongQS_flux_observation
#print axioms axis_current_zero_refutes_ConjectureA
#print axioms strongQS_intrinsic_axis
#print axioms strongQS_common_axis
end QSR.Target
