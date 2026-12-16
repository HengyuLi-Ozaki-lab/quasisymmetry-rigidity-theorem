import GainSign22
import ForceCont22

/-! The nonzero-pairing branch controls the angular defect with two powers
of the weight parameter, paying one power for the cutoff transition. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation QSR.Weighted
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.GradedFront
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1400000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

theorem gain_estimate (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (hr : 0 < r) (hR : r < R) (small : r < |ψ w-α|) (hl : 0 < l)
    (zo : IsOpen Z)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))
    (nz : pairing B u w ≠ 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ t in atTop,
      t^2 * cost (band Ω ψ w r) q χ (baseline l r) t (n B u p ψ a o) ≤
      c * (t + cost (band Ω ψ w r) q χ (baseline l r) t (forcing B u p ψ a o)) := by
  obtain ⟨d,η,hd,sg,low⟩ := gain_signed prep hl phase nz (coefficient_cont he hq prep)
  obtain ⟨A,_,est⟩ := uniform_balance ho he hq side fb prep hr hR small hl zo phase
  obtain ⟨c,hc,restore⟩ := gain_restore (A:=A) hd
  have cn : ContinuousOn (n B u p ψ a o) (band Ω ψ w r) :=
    fun x hx => (n_smooth he hq (prep.within hx) (prep.regular x hx)
      (fb.j_ne hR hx) a o).continuousAt.continuousWithinAt
  have cg := forcing_cont ho he hq fb prep hR
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 0,low] with t ht gain
  apply restore _ _ _ ht (cost_nonneg ..)
  have iv := (weighted_identity ho he hq fb prep hR zo phase t).1
  refine (gain_comparison (d:=d) (η:=η) prep.compact cn cg iv ?_).trans ?_
  · intro x hx
    exact gain_young hd ht sg
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg (χ x))) (gain x hx) _ _
  · apply add_le_add_right
    rw [mul_assoc (d*t) η]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd.le ht)
    have z := est t ht
    rcases sg with e|e
    · simpa [e] using (le_abs_self _).trans z
    · simpa [e] using (neg_le_abs _).trans z

end QSR.DC.Rate
