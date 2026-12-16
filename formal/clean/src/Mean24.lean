import FlowData24

/-! Weighted means along a magnetic flow on a compact band. The ambient
measure is restricted to the band, which need not have a smooth boundary.
Only the test weight extends smoothly with support in this band. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation Set Filter MeasureTheory
open scoped ContDiff Topology

variable {L : Set V} {B : Target.Field} {F : ℝ → V → V} {φ G : Scalar}

/-- The infinitesimal invariance statement also applies to products of
two observables by the derivative product rule. -/
theorem mean_zero (cL : IsCompact L)
    (div : ∀ x ∈ L, divergence B x = 0) (sm : ∀ x ∈ L, ContDiffAt ℝ ∞ B x)
    (sf : ContDiff ℝ ∞ φ) (supp : tsupport φ ⊆ L) (wt : ∀ x ∈ L, act B φ x = 0)
    (sG : ∀ x ∈ L, ContDiffAt ℝ ∞ G x) :
    (∫ x in L, φ x * act B G x) = 0 := by
  have sy (x) (hx : x ∈ L) : ContDiffAt ℝ ∞ (fun y => G y • B y) x :=
    (sG x hx).smul (sm x hx)
  refine Eq.trans (setIntegral_congr_fun cL.measurableSet ?_) (compact_div cL sf supp sy)
  intro x hx
  have h : act (fun y => G y • B y) φ x = 0 := by
    change fderiv ℝ φ x (G x • B x) = 0
    rw [map_smul, show fderiv ℝ φ x (B x) = 0 from wt x hx,smul_zero]
  rw [div_smul (sf.differentiable (by simp) x) ((sy x hx).differentiableAt (by simp)),
    div_smul ((sG x hx).differentiableAt (by simp)) ((sm x hx).differentiableAt (by simp)),
    h,div x hx,mul_zero,add_zero,zero_add]

theorem mean_slice (flow : BandFlow L B F) (t : ℝ) : ContDiff ℝ ∞ (F t) :=
  flow.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem mean_pull_smooth (flow : BandFlow L B F) (sG : ∀ x ∈ L, ContDiffAt ℝ ∞ G x)
    (t : ℝ) (x : V) (hx : x ∈ L) :
    ContDiffAt ℝ ∞ (fun y => G (F t y)) x :=
  (sG _ (flow.stays x hx t)).comp x (mean_slice flow t).contDiffAt

theorem mean_velocity (flow : BandFlow L B F) (sG : ∀ x ∈ L, ContDiffAt ℝ ∞ G x)
    (t : ℝ) {x : V} (hx : x ∈ L) :
    HasDerivAt (fun s => G (F s x)) (act B G (F t x)) t :=
  ((sG _ (flow.stays x hx t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (flow.velocity x hx t)

/-- Use the additive group law only at time zero. No derivative of the
vector field in the flow direction has to be transported. -/
theorem mean_pull_rate (flow : BandFlow L B F) (sG : ∀ x ∈ L, ContDiffAt ℝ ∞ G x)
    (t : ℝ) {x : V} (hx : x ∈ L) :
    act B G (F t x) = act B (fun y => G (F t y)) x := by
  have hi : HasDerivAt (fun s => G (F (t+s) x)) (act B G (F t x)) 0 := by
    simpa only [Function.comp_def,mul_one] using
      (mean_velocity flow sG t hx).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
        (add_zero _).symm
  have ho := mean_velocity flow (mean_pull_smooth flow sG t) 0 hx
  simp only [flow.zero,flow.add] at ho
  exact hi.unique ho

/-- Domination on every time interval follows from a *single* compact
bound on the product of two copies of the band. -/
theorem mean_deriv (cL : IsCompact L) (flow : BandFlow L B F)
    (sm : ∀ x ∈ L, ContDiffAt ℝ ∞ B x) (sf : ContDiff ℝ ∞ φ)
    (sG : ∀ x ∈ L, ContDiffAt ℝ ∞ G x) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in L, φ x * G (F s x))
      (∫ x in L, φ x * act B G (F t x)) t := by
  let f := fun (s : ℝ) (x : V) => φ x * G (F s x)
  let d := fun (s : ℝ) (x : V) => φ x * act B G (F s x)
  have ca : ContinuousOn (act B G) L := fun x hx =>
    (((sG x hx).fderiv_right (m:=∞) (by simp)).clm_apply (sm x hx)).continuousAt.continuousWithinAt
  have ci (s : ℝ) : ContinuousOn (f s) L := sf.continuous.continuousOn.mul
    (fun x hx => (mean_pull_smooth flow sG s x hx).continuousAt.continuousWithinAt)
  have cd : ContinuousOn (d t) L := sf.continuous.continuousOn.mul
    (ca.comp (mean_slice flow t).continuous.continuousOn (fun x hx => flow.stays x hx t))
  have bc : ContinuousOn (fun z : V × V => ‖φ z.1 * act B G z.2‖) (L ×ˢ L) :=
    ((sf.continuous.comp continuous_fst).continuousOn.mul
      (ca.comp continuous_snd.continuousOn (fun _ h => h.2))).norm
  obtain ⟨M,bound⟩ := (cL.prod cL).bddAbove_image bc
  have inL := ae_restrict_mem (μ:=volume) cL.measurableSet
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict L)
    (F:=f) (F':=d) (bound:=fun _ => M) (x₀:=t) zero_lt_one
    (Eventually.of_forall fun s => (ci s).aestronglyMeasurable cL.measurableSet)
    ((ci t).integrableOn_compact cL) (cd.aestronglyMeasurable cL.measurableSet)
    (inL.mono fun x hx s _ => bound ⟨(x,F s x),⟨hx,flow.stays x hx s⟩,rfl⟩)
    (integrableOn_const.mpr (Or.inr cL.measure_lt_top))
    (inL.mono fun x hx s _ => (mean_velocity flow sG s hx).const_mul (φ x))).2

theorem flow_mean (cL : IsCompact L) (flow : BandFlow L B F)
    (div : ∀ x ∈ L, divergence B x = 0) (sm : ∀ x ∈ L, ContDiffAt ℝ ∞ B x)
    (sf : ContDiff ℝ ∞ φ) (supp : tsupport φ ⊆ L) (wt : ∀ x ∈ L, act B φ x = 0)
    (sG : ∀ x ∈ L, ContDiffAt ℝ ∞ G x) (t : ℝ) :
    (∫ x in L, φ x * G (F t x)) = ∫ x in L, φ x * G x := by
  have hz (s : ℝ) : HasDerivAt (fun t => ∫ x in L, φ x * G (F t x)) 0 s := by
    apply (mean_deriv cL flow sm sf sG s).congr_deriv
    refine Eq.trans (setIntegral_congr_fun cL.measurableSet ?_)
      (mean_zero cL div sm sf supp wt (mean_pull_smooth flow sG s))
    exact fun x hx => congrArg (φ x * ·) (mean_pull_rate flow sG s hx)
  simpa only [flow.zero] using is_const_of_deriv_eq_zero
    (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0

end QSR.DC.Rate
