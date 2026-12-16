import Final2w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First2y

/- FIRST §§1–2, in an arbitrary field of characteristic zero.
Here n = res(m), t = res(v), ia is the product i·a.
The expansions giving these coefficients are separate input to the valuation argument. -/
variable {F : Type*} [Field F]

noncomputable def D (n : F) : F := 384 * n^3 * (n + 1)
noncomputable def G30 (n : F) : F := 29376 * n^3
noncomputable def G11 (n : F) : F := 87552 * n^5 * (n - 2)
noncomputable def C30 (n t : F) : F := -208896 * n^4 / t^2
noncomputable def C11 (n t : F) : F := 32768 * n^6 * (41 - 16*n) / t^2
noncomputable def Hstar (n w t ia : F) : F :=
  256 * ia * n^2 / t^3 + 4*n + 8 + (64 * n^2 / 19 - 40*n) * w / t
noncomputable def G02 (n w t ia : F) : F := -G11 n * Hstar n w t ia
noncomputable def C02 (n w t ia : F) : F :=
  -1179648 * n^8 * (n + 1) * w / (19 * t^3) - C11 n t * Hstar n w t ia

theorem det_eq (n t : F) :
    G30 n * C11 n t - C30 n t * G11 n = 29376 * 98304 * n^9 * (n + 1) / t^2 := by
  simp only [G30, G11, C30, C11, div_eq_mul_inv]
  ring

variable [CharZero F]

theorem pivot_ne {n : F} (hn : n ≠ 0) (hp : n + 1 ≠ 0) : D n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn)) hp

theorem det_ne {n t : F} (hn : n ≠ 0) (hp : n + 1 ≠ 0) (ht : t ≠ 0) :
    G30 n * C11 n t - C30 n t * G11 n ≠ 0 := by
  rw [det_eq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 9 hn)) hp)
    (pow_ne_zero 2 ht)

set_option maxHeartbeats 1000000 in
theorem terminal_row (w t ia : F) :
    C11 2 t * (1024 * ia / t^3 + 16 - 64 * w / t) + C02 2 w t ia = 0 := by
  unfold C02 C11 Hstar
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem terminal {n w t ia H : F}
    (hn : n ≠ 0) (hp : n + 1 ≠ 0) (hw : w ≠ 0) (ht : t ≠ 0)
    (hg : G11 n * H + G02 n w t ia = 0) (hc : C11 n t * H + C02 n w t ia = 0) :
    n = 2 ∧ H = 1024 * ia / t^3 + 16 - 64 * w / t := by
  have hdiff : H - Hstar n w t ia ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, C02, add_sub_left_comm, sub_self, add_zero] at hc
    exact div_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 8 hn)) hp) hw)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)) hc
  have htwo : n = 2 := by
    rw [G02, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hg
    have hz := (mul_eq_zero.mp hg).resolve_right hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 5 hn)))
  refine ⟨htwo, ?_⟩
  subst n
  have hcoef : C11 2 t ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 ht)
  exact mul_left_cancel₀ hcoef
    (add_right_cancel (hc.trans (terminal_row w t ia).symm))

end QSR.Integration.Ord.AxisField.Lower.First2y
