import Point21
import RateBand21

/-! Cutoff error for the compactly supported weighted flux. On the inner
transition the symmetry is genuine, so both the pressure defect and the
angular defect vanish. On the outer transition the weight costs at most one. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation
open QSR.GradedFront QSR.TransverseFlux QSR.TokamakMeridionalObstruction
open QSR.FrontCarleman QSR.FrontCramer QSR.FrontCramer.Turn
open Set MeasureTheory Filter Matrix
open scoped ContDiff Topology
open private act_smooth from QSR.Release2.a3_turn.turn_intrinsic

def trunc (B u : Target.Field) (p ψ : Scalar) (a o : V) (χ : Smooth) (x : V) : ℝ :=
  2 * χ x * act (fluxNormal ψ) χ.value x * pairing B u x * n B u p ψ a o x ^ 2

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

theorem trunc_smooth (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) (a o : V) (χ : Smooth) :
    ContDiffAt ℝ ∞ (trunc B u p ψ a o χ) x := by
  have dx := act_smooth (frame_smooth he hq ix reg).2 χ.regular.contDiffAt
  have sb := smoothAt_of_near he.smoothB (subset_closure ix)
  have su := smoothAt_of_near hq.smoothU (subset_closure ix)
  have sc : ContDiffAt ℝ ∞ (pairing B u) x :=
    (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply su
  exact ((((contDiffAt_const.mul χ.regular.contDiffAt).mul dx).mul sc).mul
    ((n_smooth he hq ix reg nz a o).pow 2))

variable (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (hr : 0 < r) (hR : r < R) (small : r < |ψ w-α|) (hl : 0 < l)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))

include he hq fb prep hR in
theorem trunc_int (t : ℝ) :
    IntegrableOn (fun x => Real.exp (t * tag q (baseline l r) x) * trunc B u p ψ a o χ x)
      (band Ω ψ w r) volume := by
  refine ContinuousOn.integrableOn_compact prep.compact ?_
  intro x hx
  have qt : ContinuousAt (tag q (baseline l r)) x :=
    continuousAt_const.mul (q.regular.continuous.continuousAt.sub continuousAt_const)
  have wt : ContinuousAt (fun y => Real.exp (t * tag q (baseline l r) y)) x :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.mul qt)
  exact (wt.mul (trunc_smooth he hq (prep.within hx) (prep.regular x hx)
    (fb.j_ne hR hx) a o χ).continuousAt).continuousWithinAt

include ho he hq side fb prep hr hR small hl phase

theorem trunc_high (hx : x ∈ band Ω ψ w r) (high : 0 < tag q (baseline l r) x) :
    trunc B u p ψ a o χ x = 0 := by
  rcases lt_or_ge (orientation ψ w α * (ψ x - ψ w)) 0 with lower|outer
  · have inner := sub_neg.mp ((split_level side small hx).trans_lt lower)
    have dz : δ ψ a o x = 0 :=
      (show x ∈ symmetrySet B ψ a o from mem_of_mem_nhds (side.lower x hx.1 inner)).2
    have uz : corrected (K a o) B p x = 0 :=
      (corrected_inner ho he hq.flux side small prep.within hx lower).self_of_nhds
    have eq := delta_n ho he hq (prep.within hx) (prep.regular x hx) (fb.j_ne hR hx) a o
    simp only [dz,zero_add,S,uz,dotProduct_zero,mul_zero,zero_div] at eq
    simp [trunc,eq]
  · have high' : baseline l r < q x := by unfold tag at high; linarith
    rw [baseline,phase x (prep.second hx),Real.exp_lt_exp] at high'
    have close : |ψ x - ψ w| < r/2 := by
      rw [← signed_abs ψ w α (ψ x - ψ w),abs_of_nonneg outer]
      by_contra! bad
      exact not_le.mpr high' (mul_le_mul_of_nonpos_left bad (by linarith))
    have local_one := cut_one ho hq.flux hr
      (show x ∈ strip Ω ψ w (r/2) from ⟨prep.within hx,close⟩)
    have dn : act (fluxNormal ψ) χ.value x = 0 := by
      rw [act,prep.value,local_one.fderiv_eq,fderiv_const]; rfl
    simp [trunc,dn]

theorem trunc_dom (hx : x ∈ band Ω ψ w r) {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (t * tag q (baseline l r) x) * trunc B u p ψ a o χ x| ≤
      |trunc B u p ψ a o χ x| := by
  rcases lt_or_ge 0 (tag q (baseline l r) x) with high|low
  · rw [trunc_high ho he hq side fb prep hr hR small hl phase hx high,mul_zero]
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht low))

theorem trunc_integral_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t →
      |∫ x in band Ω ψ w r, Real.exp (t * tag q (baseline l r) x) *
        trunc B u p ψ a o χ x| ≤ A := by
  have i0 : IntegrableOn (trunc B u p ψ a o χ) (band Ω ψ w r) volume := by
    simpa only [zero_mul,Real.exp_zero,one_mul] using trunc_int he hq fb prep hR 0
  refine ⟨∫ x in band Ω ψ w r, |trunc B u p ψ a o χ x|,
    integral_nonneg (fun _ => abs_nonneg _),?_⟩
  intro t ht
  apply abs_integral_le_integral_abs.trans
  exact setIntegral_mono_on (trunc_int he hq fb prep hR t).abs i0.abs prep.compact.measurableSet
    (fun x hx => trunc_dom ho he hq side fb prep hr hR small hl phase hx ht)

end QSR.DC.Rate
