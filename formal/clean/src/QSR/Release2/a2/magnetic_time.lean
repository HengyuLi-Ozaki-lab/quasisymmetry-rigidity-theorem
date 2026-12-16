import QSR.FluxTransport
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue

/-! Time regularity of physical observations on a single magnetic trajectory. -/
noncomputable section
namespace QSR.MagneticTime
open QSR.Target QSR.LocalJet QSR.FluxTransport Matrix Set Filter
open scoped ContDiff Topology

/-- Local analytic displacements give analytic positions by bounded point evaluation.
The Banach space and the centre of time may vary with the orbit point. -/
theorem analytic_position_of_local_lift
    {γ : ℝ → V} (lift : ∀ t : ℝ, ∃ (E : Type) (_ : NormedAddCommGroup E)
      (_ : NormedSpace ℝ E) (v : ℝ → E) (ev : E →L[ℝ] V) (x : V),
      AnalyticAt ℝ v t ∧ γ =ᶠ[𝓝 t] (fun s => x + ev (v s))) :
    AnalyticOnNhd ℝ γ univ := by
  intro t _
  obtain ⟨E, _, _, v, ev, x, hv, trace⟩ := lift t
  exact (analyticAt_const.add ((ev.analyticAt _).comp hv)).congr trace.symm

/-- Analytic position of an actual orbit suffices for both the strength and its
first physical magnetic derivative. Only pointwise spatial differentiability
of B along this orbit is needed. -/
theorem analytic_observations_of_trajectory {B : Field} {γ : ℝ → V}
    (position : AnalyticOnNhd ℝ γ univ) (velocity : ∀ t, HasDerivAt γ (B (γ t)) t)
    (smoothB : ∀ t, DifferentiableAt ℝ B (γ t)) :
    AnalyticOnNhd ℝ (strength B ∘ γ) univ ∧ AnalyticOnNhd ℝ (alongB B ∘ γ) univ ∧
    deriv (strength B ∘ γ) = alongB B ∘ γ := by
  have param : deriv γ = B ∘ γ := funext fun t => (velocity t).deriv
  have v : AnalyticOnNhd ℝ (B ∘ γ) univ := param ▸ position.deriv
  have h : AnalyticOnNhd ℝ (strength B ∘ γ) univ := by
    intro t ht
    have vd : ContDiffAt ℝ ω (B ∘ γ) t := (v t ht).contDiffAt
    exact ((dotCLM.contDiff.contDiffAt.comp t vd).clm_apply vd).analyticAt
  have eq : deriv (strength B ∘ γ) = alongB B ∘ γ := by
    funext t
    have db := smoothB t
    have ds : DifferentiableAt ℝ (strength B) (γ t) :=
      (dotCLM.differentiableAt.comp (γ t) db).clm_apply db
    exact (ds.hasFDerivAt.comp_hasDerivAt t (velocity t)).deriv
  exact ⟨h, eq ▸ h.deriv, eq⟩

/-- On a complete magnetic orbit on which the speed varies, the nonzero set of
Bh meets any continuous curvature observation which is nonzero somewhere. -/
theorem simultaneous_curvature_and_alongB {Ω : Set V} {B : Field} {p : Scalar} {γ : ℝ → V}
    (equ : Equilibrium Ω B p) (inDomain : ∀ t, γ t ∈ closure Ω)
    (position : AnalyticOnNhd ℝ γ univ) (velocity : ∀ t, HasDerivAt γ (B (γ t)) t)
    (nonconstant : ∃ s t, strength B (γ s) ≠ strength B (γ t))
    {κ : ℝ → ℝ} (continuous : Continuous κ) (curved : ∃ t, κ t ≠ 0) :
    ∃ t, κ t ≠ 0 ∧ alongB B (γ t) ≠ 0 := by
  obtain ⟨h, g, eq⟩ := analytic_observations_of_trajectory position velocity
    (fun t => (smoothAt_of_near equ.smoothB (inDomain t)).differentiableAt (by simp))
  by_contra bad
  obtain ⟨c, hc⟩ := curved
  have z : alongB B ∘ γ =ᶠ[𝓝 c] 0 := by
    filter_upwards [continuous.continuousAt.eventually_ne hc] with s hs
    by_contra hz
    exact bad ⟨s, hs, hz⟩
  have all := g.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ c) z
  obtain ⟨s, t, diff⟩ := nonconstant
  exact diff (is_const_of_deriv_eq_zero (fun q => (h q (mem_univ q)).differentiableAt)
    (fun q => eq ▸ all (mem_univ q)) s t)

#print axioms analytic_position_of_local_lift
#print axioms analytic_observations_of_trajectory
#print axioms simultaneous_curvature_and_alongB
end QSR.MagneticTime
