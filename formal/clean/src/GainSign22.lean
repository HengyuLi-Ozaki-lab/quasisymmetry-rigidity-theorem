import GainScalar22

/-! Uniform lower bound for the signed gain on the full compact band. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation QSR.Weighted
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.GradedFront
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1300000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

theorem gain_signed (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (hl : 0 < l)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))
    (nz : pairing B u w ≠ 0) (cc : ContinuousOn (coefficient B u ψ) (band Ω ψ w r)) :
    ∃ d η : ℝ, 0 < d ∧ (η = 1 ∨ η = -1) ∧ ∀ᶠ t in atTop, ∀ x ∈ band Ω ψ w r,
      2*d*t ≤ η*(2*t*l*orientation ψ w α*q x*pairing B u x - coefficient B u ψ x) := by
  obtain ⟨σ,hs,hc,hb⟩ := prep.split.nonzero nz
  let η := σ*orientation ψ w α
  have sg : η = 1 ∨ η = -1 := by
    rcases two_signs ψ w α with j|j <;> rcases hs with i|i <;> simp [η,j,i]
  let q₀ := Real.exp (-l*r)
  have hq : 0 < q₀ := Real.exp_pos _
  let d := l*q₀*(|pairing B u w|/2)/2
  have hd : 0 < d := half_pos (mul_pos (mul_pos hl hq) hc)
  obtain ⟨M,hM⟩ := prep.compact.exists_bound_of_continuousOn cc
  refine ⟨d,η,hd,sg,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (M/d)] with t ht big
  intro x hx
  have qt : q₀ ≤ q x := by
    rw [phase x (prep.second hx)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hl.le)
    exact (le_abs_self _).trans (by rw [signed_abs]; exact hx.2)
  have ov : orientation ψ w α ^ 2 = 1 := by
    rcases two_signs ψ w α with i|i <;> simp [i]
  have m : η*coefficient B u ψ x ≤ M := by
    have c := hM x hx
    rw [Real.norm_eq_abs] at c
    rcases sg with e|e
    · simpa [e] using (le_abs_self _).trans c
    · simpa [e] using (neg_le_abs _).trans c
  have y : 4*d ≤ η*(2*l*orientation ψ w α*q x*pairing B u x) := by
    calc
      _ = 2*l*(q₀*(|pairing B u w|/2)) := by unfold d; ring
      _ ≤ 2*l*(q x*(σ*pairing B u x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul qt (hb x hx).1.le hc.le (hq.le.trans qt))
          (mul_nonneg (by norm_num) hl.le)
      _ = _ := by
        unfold η
        linear_combination -2*l*q x*σ*pairing B u x*ov
  have md : M ≤ t*d := (div_le_iff₀ hd).mp big
  have y' := mul_le_mul_of_nonneg_left y ht
  linear_combination y' + m + md + mul_nonneg ht hd.le

end QSR.DC.Rate
