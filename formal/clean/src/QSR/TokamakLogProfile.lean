import QSR.TokamakInnerCommutator
import QSR.TokamakRadialPhase

/-! The physical Rellich phase is a single admissible cutoff profile at every
positive radius. Its separation constant is uniform in the large parameter. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target Set
open scoped ContDiff Topology

def logProfile (L k t : ℝ) := L*t + k*Real.exp (-t)

theorem log_profile_derivatives (L k : ℝ) :
    ContDiff ℝ ∞ (logProfile L k) ∧ deriv (logProfile L k) = (fun t => L-k*Real.exp (-t)) ∧
    deriv (deriv (logProfile L k)) = (fun t => k*Real.exp (-t)) := by
  have first : deriv (logProfile L k) = (fun t => L-k*Real.exp (-t)) := by
    ext t
    have d := ((hasDerivAt_id t).const_mul L).add (((hasDerivAt_id t).neg.exp).const_mul k)
    simpa [logProfile,sub_eq_add_neg] using d.deriv
  refine ⟨(contDiff_const.mul contDiff_id).add (contDiff_const.mul contDiff_id.neg.exp),first,?_⟩
  rw [first]; ext t
  have d := ((((hasDerivAt_id t).neg.exp).const_mul k).const_sub L).deriv
  simpa using d

theorem log_profile_at_radius (L k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    logProfile L k (-Real.log (cartLength (x-o))) = radialPhase L k o x ∧
    deriv (deriv (logProfile L k)) (-Real.log (cartLength (x-o))) = k*cartLength (x-o) := by
  obtain ⟨_,_,d⟩ := log_profile_derivatives L k
  simp [d,logProfile,radialPhase,Real.exp_log hr]

/-- The growth constants may depend on L. The lower separation slope L/2 and
the same profile work on every interior annulus with outer radius at most R. -/
theorem log_profile_cutoff_conditions (o : V) {a L R : ℝ} (ap : 0 < a) (lp : 0 < L)
    (rp : 0 < R) (small : R ≤ 1/(2*a)) :
    let H := logProfile L (a*L)
    Measurable H ∧ TokamakInnerWeightBound o H ∧ MonotoneOn H (Ici (-Real.log R)) ∧
    ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ R →
      (1/2)*L*Real.log (s/r) ≤ H (-Real.log r) - H (-Real.log s) := by
  intro H
  obtain ⟨sm,d,_⟩ := log_profile_derivatives L (a*L)
  have growth : TokamakInnerWeightBound o H := by
    apply tokamak_log_affine_inner_weight o H ⌈L⌉₊ (a*L) 0
    intro t ht
    have e : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    change L*t + a*L*Real.exp (-t) ≤ _
    linarith only [mul_le_mul_of_nonneg_right (Nat.le_ceil L) ht,
      mul_le_mul_of_nonneg_left e (mul_nonneg ap.le lp.le)]
  have slope (t : ℝ) (ht : t ∈ Ici (-Real.log R)) : L/2 ≤ deriv H t := by
    change _ ≤ deriv (logProfile L (a*L)) t
    rw [d]
    have e : Real.exp (-t) ≤ R := (Real.exp_le_exp.mpr (by change -Real.log R ≤ t at ht; linarith)).trans_eq (Real.exp_log rp)
    have size := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp small) lp.le
    nlinarith only [mul_le_mul_of_nonneg_left e (mul_nonneg ap.le lp.le),size]
  have gain := (convex_Ici (-Real.log R)).mul_sub_le_image_sub_of_le_deriv
    sm.continuous.continuousOn (sm.differentiable (by simp)).differentiableOn
    (fun t ht => slope t (interior_subset ht))
  refine ⟨sm.continuous.measurable,growth,?_,?_⟩
  · exact fun t ht s hs le => sub_nonneg.mp ((mul_nonneg (half_pos lp).le (sub_nonneg.mpr le)).trans (gain t ht s hs le))
  · intro r s hr rs sr
    have hs := hr.trans_le rs
    have tr : -Real.log R ≤ -Real.log s := neg_le_neg (Real.log_le_log hs sr)
    have ts : -Real.log s ≤ -Real.log r := neg_le_neg (Real.log_le_log hr rs)
    have u := gain (-Real.log s) tr (-Real.log r) (tr.trans ts) ts
    rw [Real.log_div hs.ne' hr.ne']
    linarith

#print axioms log_profile_derivatives
#print axioms log_profile_at_radius
#print axioms log_profile_cutoff_conditions
end QSR.TokamakRellich
