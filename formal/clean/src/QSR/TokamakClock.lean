import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth parameter dependence for the clock along the true angular generator.
The fixed interval can be oriented in either direction. All regularity hypotheses
are local to the integration segment and the open set of labels. -/
noncomputable section
namespace QSR.Target
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Interval
universe u
variable {E Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Fréchet differentiation under the fixed interval integral with the true
parameter derivative. Smoothness only on the segment suffices. -/
theorem clock_integral_partial {a b : ℝ} {D : Set E} (hD : IsOpen D)
    {F : E × ℝ → Y} (smooth : ∀ x ∈ D, ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ F (x,t))
    {x : E} (hx : x ∈ D) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  let L := fun p : E × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have dy (y : E) (hy : y ∈ D) (t : ℝ) (ht : t ∈ uIcc a b) :
      HasFDerivAt (fun j => F (j,t)) (L (y,t)) y :=
    ((smooth y hy t ht).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y t)
  have regL (y : E) (hy : y ∈ D) (t : ℝ) (ht : t ∈ uIcc a b) :
      ContDiffAt ℝ ∞ L (y,t) :=
    ((smooth y hy t ht).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x ε).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (f := L) (fun p hp => (regL p.1 (hball hp.1) p.2 hp.2).continuousAt.continuousWithinAt)
  have ct (y : E) (hy : y ∈ D) : ContinuousOn (fun t => F (y,t)) (uIcc a b) :=
    fun t ht => ((smooth y hy t ht).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have cl (y : E) (hy : y ∈ D) : ContinuousOn (fun t => L (y,t)) (uIcc a b) :=
    fun t ht => ((regL y hy t ht).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => L (y,t)) (bound := fun _ => M) hε
  · filter_upwards [hD.mem_nhds hx] with y hy
    exact ((ct y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (ct x hx).intervalIntegrable
  · exact ((cl x hx).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact ae_of_all _ fun t ht y hy => hM (y,t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun t ht y hy => dy y (hball (ball_subset_closedBall hy)) t
      (uIoc_subset_uIcc ht)

private theorem clock_integral_finite {a b : ℝ} {D : Set E} (hD : IsOpen D) (n : ℕ)
    {F : E × ℝ → Y} (smooth : ∀ x ∈ D, ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ F (x,t))
    {x : E} (hx : x ∈ D) : ContDiffAt ℝ n (fun y => ∫ t in a..b, F (y,t)) x := by
  induction n generalizing Y with
  | zero =>
    exact contDiffAt_zero.mpr ⟨D, hD.mem_nhds hx, fun y hy =>
      (clock_integral_partial hD smooth hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    let L := fun p : E × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fun y => ∫ t in a..b, L (y,t), ⟨D,hD.mem_nhds hx,?_⟩,?_⟩
    · exact fun y hy => clock_integral_partial hD smooth hy
    · apply ih
      exact fun y hy t ht =>
        ((smooth y hy t ht).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

/-- A smooth family integrated over a fixed compact segment is smooth in its
parameters on the original open label set. -/
theorem tokamak_fixed_interval_integral_smooth {a b : ℝ} {D : Set E} (hD : IsOpen D)
    {F : E × ℝ → Y} (smooth : ∀ x ∈ D, ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ F (x,t))
    {x : E} (hx : x ∈ D) : ContDiffAt ℝ ∞ (fun y => ∫ t in a..b, F (y,t)) x :=
  contDiffAt_infty.mpr fun n => clock_integral_finite hD n smooth hx

#print axioms clock_integral_partial
#print axioms tokamak_fixed_interval_integral_smooth

section Angle
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

/-- Time elapsed from angle zero to the given angle along a fixed label.
The angular velocity and the resulting clock are expressed in the same chart. -/
def tokamakAngleClock (v : ℝ × P → ℝ) (q : ℝ × P) : ℝ :=
  ∫ t in (0 : ℝ)..q.1, (v (t,q.2))⁻¹

/-- Smoothness of the elapsed time simultaneously in angle and label, and its
actual angular derivative. The convex angular interval may contain either sign
of angle. No positivity, periodic extension, or global smoothness is needed. -/
theorem tokamak_angle_clock_smooth {I : Set ℝ} {D : Set P}
    (hI : IsOpen I) (hD : IsOpen D) (conv : Convex ℝ I) (zeroMem : 0 ∈ I)
    {v : ℝ × P → ℝ} (regular : ∀ q ∈ I ×ˢ D, ContDiffAt ℝ ∞ v q)
    (nonzero : ∀ q ∈ I ×ˢ D, v q ≠ 0) {θ : ℝ} {w : P} (hθ : θ ∈ I) (hw : w ∈ D) :
    ContDiffAt ℝ ∞ (tokamakAngleClock v) (θ,w) ∧
    HasDerivAt (fun s => tokamakAngleClock v (s,w)) (v (θ,w))⁻¹ θ ∧
    fderiv ℝ (tokamakAngleClock v) (θ,w) (1,0) = (v (θ,w))⁻¹ := by
  let G : (ℝ × P) × ℝ → ℝ := fun p => (v (p.2 * p.1.1, p.1.2))⁻¹
  have scaled (s t : ℝ) (hs : s ∈ I) (ht : t ∈ uIcc (0:ℝ) 1) : t * s ∈ I := by
    have bounds : 0 ≤ t ∧ t ≤ 1 := by simpa [uIcc_of_le zero_le_one] using ht
    have inI := conv zeroMem hs (sub_nonneg.mpr bounds.2) bounds.1 (sub_add_cancel 1 t)
    simpa using inI
  have rg (q : ℝ × P) (hq : q ∈ I ×ˢ D) (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ G (q,t) := by
    have inside : (t*q.1,q.2) ∈ I ×ˢ D := ⟨scaled q.1 t hq.1 ht,hq.2⟩
    have arg : ContDiff ℝ ∞ (fun p : (ℝ × P) × ℝ => (p.2 * p.1.1,p.1.2)) :=
      (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)
    change ContDiffAt ℝ ∞ ((fun a => (v a)⁻¹) ∘ fun p : (ℝ × P) × ℝ => (p.2 * p.1.1,p.1.2)) (q,t)
    exact ((regular _ inside).inv (nonzero _ inside)).comp (q,t) arg.contDiffAt
  have integral := tokamak_fixed_interval_integral_smooth (hI.prod hD) rg
    (show (θ,w) ∈ I ×ˢ D from ⟨hθ,hw⟩)
  have scaleEq : (fun q : ℝ × P => q.1 * ∫ t in (0:ℝ)..1, G (q,t)) = tokamakAngleClock v := by
    funext q
    simpa only [G, tokamakAngleClock, smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun t => (v (t,q.2))⁻¹) (a := 0) (b := 1) q.1)
  have sm : ContDiffAt ℝ ∞ (tokamakAngleClock v) (θ,w) :=
    scaleEq ▸ contDiffAt_fst.mul integral
  let g := fun t => (v (t,w))⁻¹
  have ct (t : ℝ) (ht : t ∈ I) : ContinuousAt g t := by
    change ContinuousAt ((fun p => (v p)⁻¹) ∘ fun j : ℝ => (j,w)) t
    exact ((regular (t,w) ⟨ht,hw⟩).inv (nonzero _ ⟨ht,hw⟩)).continuousAt.comp (f := fun j : ℝ => (j,w))
      (continuousAt_id.prodMk continuousAt_const)
  have onI : ContinuousOn g I := fun t ht => (ct t ht).continuousWithinAt
  have tangent : HasDerivAt (fun t => tokamakAngleClock v (t,w)) (v (θ,w))⁻¹ θ :=
    intervalIntegral.integral_hasDerivAt_right
      ((onI.mono (conv.ordConnected.uIcc_subset zeroMem hθ)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hI onI θ hθ) (ct θ hθ)
  have along : HasDerivAt (fun s => tokamakAngleClock v (s,w))
      (fderiv ℝ (tokamakAngleClock v) (θ,w) (1,0)) θ :=
    (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,w)) θ
      (HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ w))
  exact ⟨sm,tangent,along.unique tangent⟩

#print axioms tokamak_angle_clock_smooth
end Angle
end QSR.Target
