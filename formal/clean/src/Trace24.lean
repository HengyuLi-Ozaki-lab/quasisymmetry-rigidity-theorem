import FlowData24

/-! A bounded hitting time gives a pointwise integral estimate. No measurable
choice of hitting times, and no hypothesis on the sign of the derivative. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.RotationVariation MeasureTheory Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1000000

theorem integral_square_bound {H : ℝ} (hp : 0 < H) {g : ℝ → ℝ} (cg : Continuous g) :
    (∫ s in Icc (-H) H, ‖g s‖)^2 ≤ (2 * H) * ∫ s in Icc (-H) H, g s ^ 2 := by
  let L := Icc (-H) H
  let m := ∫ s in L, ‖g s‖
  have im : IntegrableOn (fun s => ‖g s‖) L volume :=
    cg.norm.continuousOn.integrableOn_compact isCompact_Icc
  have isq : IntegrableOn (fun s => g s ^ 2) L volume :=
    (cg.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have ic : IntegrableOn (fun _ : ℝ => m^2) L volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have e := setIntegral_mono_on (im.const_mul (2*m*(2*H))) (((isq.const_mul ((2*H)^2))).add ic)
    measurableSet_Icc (by
      intro s _
      have eq : ‖g s‖ ^ 2 = g s ^ 2 := by rw [Real.norm_eq_abs,sq_abs]
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (2*H*‖g s‖-m),congrArg (fun x : ℝ => (2*H)^2*x) eq])
  simp only [Pi.add_apply] at e
  rw [integral_const_mul,integral_add (isq.const_mul _) ic,integral_const_mul,
    setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul] at e
  apply le_of_mul_le_mul_left _ (show 0 < 2*H by positivity)
  change 2*H*m^2 ≤ 2*H*(2*H*∫ s in L, g s ^ 2)
  change 2*m*(2*H)*m ≤ (2*H)^2*(∫ s in L, g s ^ 2) + (H - -H)*m^2 at e
  linarith only [e]

theorem trace_bound {v g : ℝ → ℝ} {s H : ℝ} (hp : 0 < H)
    (cg : Continuous g) (dv : ∀ r, HasDerivAt v (g r) r)
    (hs : s ∈ Icc (-H) H) (hit : v s = 0) :
    v 0 ^ 2 ≤ (2*H) * ∫ r in Icc (-H) H, g r ^ 2 := by
  have eq : (∫ r in s..0, g r) = v 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dv r)
      (cg.intervalIntegrable _ _),hit,sub_zero]
  have sub : uIoc s 0 ⊆ Icc (-H) H :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ⟨neg_nonpos.mpr hp.le,hp.le⟩)
  have h := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (μ:=volume) (f:=g) (a:=s) (b:=0)
  rw [eq] at h
  have im : IntegrableOn (fun r => ‖g r‖) (Icc (-H) H) volume :=
    cg.norm.continuousOn.integrableOn_compact isCompact_Icc
  have b := h.trans (setIntegral_mono_set im (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => sub hx))
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (integral_square_bound hp cg)

theorem trajectory_bound {L : Set V} {B : Target.Field} {F : ℝ → V → V}
    {v G : Scalar} {H : ℝ} (flow : BandFlow L B F) (hp : 0 < H)
    (sv : ∀ x ∈ L, ContDiffAt ℝ ∞ v x) (sg : ∀ x ∈ L, ContDiffAt ℝ ∞ G x)
    (vel : ∀ x ∈ L, act B v x = G x)
    (hit : ∀ x ∈ L, ∃ s ∈ Icc (-H) H, v (F s x) = 0) (x : V) (hx : x ∈ L) :
    v x ^ 2 ≤ (2*H) * ∫ s in Icc (-H) H, G (F s x) ^ 2 := by
  obtain ⟨s,hs,zero⟩ := hit x hx
  have cg : Continuous (fun r => G (F r x)) := continuous_iff_continuousAt.mpr fun r =>
    (sg _ (flow.stays x hx r)).continuousAt.comp (f:=fun s => F s x) (flow.velocity x hx r).continuousAt
  have dv (r : ℝ) : HasDerivAt (fun a => v (F a x)) (G (F r x)) r := by
    rw [← vel _ (flow.stays x hx r)]
    exact ((sv _ (flow.stays x hx r)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (flow.velocity x hx r)
  simpa only [flow.zero] using trace_bound hp cg dv hs zero

end QSR.DC.Rate
