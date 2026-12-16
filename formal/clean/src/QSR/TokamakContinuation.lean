import QSR.DenseRank
import QSR.RotationVariation
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Real analytic continuation of the actual rotation commutator from Cartesian
flatness at one interior mark. Smoothness at the boundary suffices there. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Matrix Filter Set
open scoped Topology ContDiff

private theorem germ_zero_of_flat {F : Field} {x : V} (ha : AnalyticAt ℝ F x)
    (flat : ∀ n, iteratedFDeriv ℝ n F x = 0) : F =ᶠ[𝓝 x] 0 := by
  obtain ⟨p,r,series⟩ := ha
  filter_upwards [EMetric.ball_mem_nhds x series.r_pos] with y hy
  have h : y-x ∈ EMetric.ball (0:V) r := by simpa [edist_eq_enorm_sub] using hy
  have sum := series.hasSum_iteratedFDeriv h
  simp only [flat,ContinuousMultilinearMap.zero_apply,smul_zero,add_sub_cancel] at sum
  exact sum.unique (hasSum_zero (α := V) (β := ℕ))

private theorem rotation_smooth (a o : V) : ContDiff ℝ ω (K a o) :=
  (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)

private theorem variation_smooth {B : Field} {x a o : V} {n : WithTop ℕ∞}
    (hb : ContDiffAt ℝ (n+1) B x) : ContDiffAt ℝ n (variation (K a o) B) x := by
  have hk := rotation_smooth a o
  exact ((hb.fderiv_right (m := n) le_rfl).clm_apply (hk.of_le le_top).contDiffAt).sub
    ((hk.contDiffAt.fderiv_right (m := n) le_top).clm_apply (hb.of_le (by exact le_self_add)))

/-- For an analytic interior field, one flat rotation commutator vanishes on
the entire original closure. Only the original smoothness is used at its boundary. -/
theorem analytic_rotation_flat_on_closure {Ω : Set V} {B : Field} {p : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (ana : AnalyticOnNhd ℝ B Ω)
    {a o x : V} (hx : x ∈ Ω)
    (flat : ∀ n, iteratedFDeriv ℝ n (variation (K a o) B) x = 0) :
    EqOn (variation (K a o) B) 0 (closure Ω) := by
  have ha : AnalyticOnNhd ℝ (variation (K a o) B) Ω := by
    intro y hy
    apply ContDiffAt.analyticAt
    apply variation_smooth
    simpa using (ana y hy).contDiffAt
  have eqn := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero ho.isConnected.isPreconnected hx
    (germ_zero_of_flat (ha x hx) flat)
  intro y hy
  have cont : ContinuousAt (variation (K a o) B) y := by
    apply (variation_smooth (n := 0) (a := a) (o := o) _).continuousAt
    exact (smoothAt_of_near he.smoothB hy).of_le (by norm_num)
  exact tendsto_nhds_unique_of_frequently_eq cont continuousAt_const
    ((mem_closure_iff_frequently.mp hy).mono fun v hv => eqn hv)

/-- The remaining physical input to analytic T0 is the flat Cartesian jet.
Once it is available, the initial flux and generator themselves give a full output. -/
theorem analytic_flat_rotation_gives_output {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ana : AnalyticOnNhd ℝ B Ω) {a o x : V} (an : a ≠ 0) (hx : x ∈ Ω)
    (flat : ∀ n, iteratedFDeriv ℝ n (variation (K a o) B) x = 0) :
    StrongQS Ω B p ψ u ∧ Killing Ω u := by
  refine ⟨hq,analytic_local_rotation_gives_killing (o := o) ho he hq ana an hx ?_⟩
  have all := analytic_rotation_flat_on_closure ho he ana hx flat
  filter_upwards [ho.isOpen.mem_nhds hx] with y hy
  have dK : fderiv ℝ (K a o) y = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
  have van : fderiv ℝ B y (K a o y) - fderiv ℝ (K a o) y (B y) = 0 := all (subset_closure hy)
  rw [dK] at van
  exact sub_eq_zero.mp van

#print axioms analytic_rotation_flat_on_closure
#print axioms analytic_flat_rotation_gives_output
end QSR.Target
