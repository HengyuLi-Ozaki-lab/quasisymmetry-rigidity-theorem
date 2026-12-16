import AnalyticExtension
import Mathlib.Analysis.Calculus.MeanValue

/-! Only one interval on which the denominator is nonzero is needed
to identify a constant of the ambient differential field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Set Filter Metric
open scoped Topology

private theorem quotient_zero {a b : R} (hb : b ≠ 0) (hz : δ (inc a / inc b) = 0) :
    D a * b - a * D b = 0 := by
  rw [δ_frac a b hb] at hz
  apply inc_injective
  rw [map_sub,map_mul,map_mul,map_zero]
  exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (inc_ne hb))

theorem quotient_constant {a b : R} (hb : b ≠ 0) (hz : δ (inc a / inc b) = 0) :
    ∃ c : ℂ, a = algebraMap ℂ R c * b := by
  have hz' := quotient_zero hb hz
  obtain ⟨s,_,hs⟩ := arc_ne hb isOpen_univ univ_nonempty
  obtain ⟨r,hr,hn⟩ := Metric.mem_nhds_iff.mp ((analytic b s).continuousAt.eventually_ne hs)
  let f := fun t => a.val t / b.val t
  have hd (t : ℝ) (ht : t ∈ ball s r) : HasDerivAt f 0 t := by
    have eq : deriv a.val t * b.val t - a.val t * deriv b.val t = 0 :=
      congrArg (value t) hz'
    have ht' : b.val t ≠ 0 := hn ht
    have h := (analytic a t).differentiableAt.hasDerivAt.div
      (analytic b t).differentiableAt.hasDerivAt ht'
    rw [eq,zero_div] at h
    exact h
  obtain ⟨c,hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball s r).isPreconnected
    (show DifferentiableOn ℝ f (ball s r) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv)
  refine ⟨c,faithful isOpen_ball (nonempty_ball.mpr hr : (ball s r).Nonempty) ?_⟩
  funext t
  exact (div_eq_iff (show b.val t.val ≠ 0 from hn t.property)).mp (hc t.val t.property)

attribute [local instance] axisModule

theorem constant_iff (x : K) : δ x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ K c := by
  obtain ⟨a,b,hb,rfl⟩ := fractions x
  constructor
  · intro hz
    obtain ⟨c,h⟩ := quotient_constant hb hz
    refine ⟨c,(div_eq_iff (inc_ne hb)).mpr ?_⟩
    rw [h,map_mul,inc.commutes]
  · rintro ⟨c,h⟩
    rw [h]
    exact δ.map_algebraMap c

end QSR.Integration.Ord.AxisField
