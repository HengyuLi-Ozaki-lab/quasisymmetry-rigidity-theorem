import FourData

/-! Contract the first two quartic numerators before imposing any
nonzero twist condition. Only the strict Pinney signs enter the last step. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Target QSR.LocalJet QSR.PinCert

set_option maxHeartbeats 900000 in
theorem raw_quartic (c M t : ℝ) : ev c M t rawA = Pivot.quartic M c t := by
  simp only [rawA,ev,xe,he,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,mul_zero,
    add_zero,zero_add,Pivot.quartic]
  ring

theorem quartic_from_pair {c M t : ℝ} {q : Free} (hc : c ≠ 0)
    (h0 : num0 c M t q = 0) (h1 : num1 c M t q = 0) : Pivot.quartic M c t = 0 := by
  have e := contractA c M t q
  rw [h0,h1,raw_quartic,mul_zero,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))

theorem consequence {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (pin : Pivot.PinneyCase m) {z : High}
    (s : Seven (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z) :
    Pivot.quartic (Pivot.M m) (Pivot.c m) (Pivot.t₀ m) = 0 ∧ m.lam ≠ 0 := by
  obtain ⟨hc,hm⟩ := pin.signs
  obtain ⟨a,b,_⟩ := s ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  have f := quartic_from_pair hc.ne' a b
  refine ⟨f,?_⟩
  intro h
  have mpos : 0 < Pivot.M m := lt_trans (by positivity) hm
  have gap : 0 < (Pivot.M m)^2 - 4*(Pivot.c m)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hm) (show 0 < Pivot.M m + 2*Pivot.c m by positivity)]
  have ht : Pivot.t₀ m = 0 := by simp [Pivot.t₀,h]
  rw [ht] at f
  norm_num [Pivot.quartic] at f
  exact (ne_of_gt (by positivity : 0 < (Pivot.M m ^ 2 - 4 * Pivot.c m ^ 2) *
    Pivot.c m ^ 2 + Pivot.c m ^ 4 * (3 * Pivot.M m))) f

end QSR.Integration.Ord.Lead.Perm.Body.Four
