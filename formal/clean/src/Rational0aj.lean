import Mathlib.Data.ZMod.Basic
import Law0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000

theorem mod7 : ∀ x y : ZMod 7, 4*x^3-42*x^2*y+93*x*y^2-46*y^3=0 → x=0 ∧ y=0 := by
  decide +kernel

theorem cubic_rat (β : ℚ) : 4*β^3-42*β^2+93*β-46≠0 := by
  intro h
  have nd : (β.den:ℚ)≠0 := Nat.cast_ne_zero.mpr β.den_ne_zero
  rw [← Rat.num_div_den β] at h
  have hh : 4*(β.num:ℚ)^3-42*(β.num:ℚ)^2*β.den+93*(β.num:ℚ)*β.den^2-46*(β.den:ℚ)^3=0 := by
    field_simp at h
    apply mul_left_cancel₀ (pow_ne_zero 3 nd)
    linear_combination h
  have he : 4*β.num^3-42*β.num^2*β.den+93*β.num*β.den^2-46*(β.den:ℤ)^3=0 := by
    exact_mod_cast hh
  have hz := congrArg (fun a : ℤ => (a:ZMod 7)) he
  simp only [Int.cast_zero,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_ofNat] at hz
  obtain ⟨m,n⟩ := mod7 _ _ hz
  have hd : 7∣β.den := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp n
  have hm : 7∣β.num.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp m)
  exact (by decide : (7:ℕ)≠1) (Nat.eq_one_of_dvd_coprimes β.reduced hm hd)

variable {F : Type} [Field F] [CharZero F] {β : ℚ}

theorem no_high (lo : 0<β) (hi : β<1) (t : F)
    (A : 2*t^2-10*t+β+10=0)
    (B : 4*t^3+2*t^2*β-40*t^2-13*t*β+130*t-(β:F)^2+26*β-144=0) : False := by
  have ev : -2*(t-3)*(t-2)*(4*t^2-25*t+42)=0 := by
    linear_combination B-(4*t^2-23*t-β+36)*A
  simp only [mul_eq_zero,neg_eq_zero,show (2:F)≠0 by norm_num,false_or,sub_eq_zero] at ev
  rcases ev with (h|h)|h
  · rw [h] at A
    have : β=2 := by exact_mod_cast (show (β:F)=2 by linear_combination A)
    linarith
  · rw [h] at A
    have : β=2 := by exact_mod_cast (show (β:F)=2 by linear_combination A)
    linarith
  have ht : 5*t=22-2*β := by linear_combination 2*A-h
  have d : (8*(22-2*(β:F))-125)^2+25*47=0 := by
    rw [←ht]
    linear_combination 400*h
  have e : (8*(22-2*β)-125)^2+25*47=0 := by exact_mod_cast d
  nlinarith [sq_nonneg (8*(22-2*β)-125)]

theorem minor_two (lo : 0<β) (hi : β<1) :
    (β:F)^2+3*β-7≠0 := by
  intro t
  have e : β^2+3*β-7=0 := by exact_mod_cast t
  nlinarith

theorem delta_three (lo : 0<β) (hi : β<1)
    (d : ((β:F)-2)*(β-1)^2*(β+1)*(2*β-1)*(4*β^3-42*β^2+93*β-46)=0) : β=1/2 := by
  have e : (β-2)*(β-1)^2*(β+1)*(2*β-1)*(4*β^3-42*β^2+93*β-46)=0 := by exact_mod_cast d
  have z1 : β-2≠0 := by linarith
  have z2 : (β-1)^2≠0 := pow_ne_zero _ (by linarith)
  have z3 : β+1≠0 := by linarith
  have z4 := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (cubic_rat β))).resolve_left (mul_ne_zero (mul_ne_zero z1 z2) z3)
  linarith

end QSR.Integration.Ord.AxisField.Lower.Double0aj
