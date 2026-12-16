import Mean24

/-! From a common finite time window to the global weighted estimate.
Fubini is used on the compact product L × [-H,H] with the restricted
ambient volume and the restricted Lebesgue measure. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation Set MeasureTheory
open scoped ContDiff

theorem flow_average_bound {L : Set V} {B : Target.Field} {F : ℝ → V → V}
    {φ G v : Scalar} {H : ℝ} (cL : IsCompact L) (flow : BandFlow L B F)
    (div : ∀ x ∈ L, divergence B x = 0) (sm : ∀ x ∈ L, ContDiffAt ℝ ∞ B x)
    (sf : ContDiff ℝ ∞ φ) (supp : tsupport φ ⊆ L) (wt : ∀ x ∈ L, act B φ x = 0)
    (pos : ∀ x ∈ L, 0 ≤ φ x) (sG : ∀ x ∈ L, ContDiffAt ℝ ∞ G x)
    (cv : ContinuousOn v L) (hH : 0 < H)
    (pt : ∀ x ∈ L, v x ^ 2 ≤ (2*H) * ∫ s in Icc (-H) H, G (F s x) ^ 2) :
    (∫ x in L, φ x * v x ^ 2) ≤ 4 * H ^ 2 * (∫ x in L, φ x * G x ^ 2) := by
  let J := Icc (-H) H
  let P := fun (x : V) (s : ℝ) => φ x * G (F s x) ^ 2
  have cG : ContinuousOn G L := fun x hx => (sG x hx).continuousAt.continuousWithinAt
  have cF : Continuous (fun z : V × ℝ => F z.2 z.1) :=
    flow.smooth.continuous.comp (continuous_snd.prodMk continuous_fst)
  have inL : MapsTo (fun z : V × ℝ => F z.2 z.1) (L ×ˢ J) L :=
    fun z hz => flow.stays z.1 hz.1 z.2
  have pp : ContinuousOn (Function.uncurry P) (L ×ˢ J) :=
    (sf.continuous.comp continuous_fst).continuousOn.mul ((cG.comp cF.continuousOn inL).pow 2)
  have ip : Integrable (Function.uncurry P) ((volume.restrict L).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact pp.integrableOn_compact (cL.prod isCompact_Icc)
  have left : IntegrableOn (fun x => φ x * v x ^ 2) L volume :=
    (sf.continuous.continuousOn.mul (cv.pow 2)).integrableOn_compact cL
  have right : IntegrableOn (fun x => (2*H) * ∫ s in J, P x s) L volume :=
    ip.integral_prod_left.const_mul _
  have estimate := setIntegral_mono_on left right cL.measurableSet (by
    intro x hx
    dsimp only [P,J]
    rw [integral_const_mul,mul_left_comm (2*H)]
    exact mul_le_mul_of_nonneg_left (pt x hx) (pos x hx))
  have fixed (s : ℝ) : (∫ x in L, P x s) = ∫ x in L, φ x * G x ^ 2 :=
    flow_mean (G:=fun y => G y ^ 2) cL flow div sm sf supp wt (fun y hy => (sG y hy).pow 2) s
  apply estimate.trans
  rw [integral_const_mul,integral_integral_swap (f:=P) ip]
  simp_rw [fixed]
  rw [setIntegral_const,show volume.real J = 2*H by
    rw [show J = Icc (-H) H from rfl,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring,smul_eq_mul]
  exact le_of_eq (by ring)

end QSR.DC.Rate
