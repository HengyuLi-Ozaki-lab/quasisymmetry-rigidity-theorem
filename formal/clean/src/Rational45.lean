import Assembly44

/-! If d t = m modulo H and d E ⊆ H, the coefficient of m on E(t)
is the ordinary rational-function derivative. It cannot act as a
nonzero positive-integer multiple on a nonzero element of E(t). -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Polynomial
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
    {d : Derivation ℂ F F} {E T H : IntermediateField ℂ F} {m t : F}

omit [CharZero F] in
theorem fraction_slope_ne (tr : Transcendental E t) (p q : E[X])
    (hp : aeval t p ≠ 0) (hq : aeval t q ≠ 0) (n : ℕ) (hn : 0 < n) :
    (aeval t (derivative p) * aeval t q - aeval t p * aeval t (derivative q)) /
      (aeval t q)^2 ≠ (n:F)*(aeval t p/aeval t q) := by
  have pn : p ≠ 0 := by rintro rfl; exact hp (map_zero _)
  have qn : q ≠ 0 := by rintro rfl; exact hq (map_zero _)
  have drop : (derivative p*q-p*derivative q).degree < (p*q).degree := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    rw [degree_mul,degree_mul,degree_mul]
    exact max_lt (WithBot.add_lt_add_right (degree_ne_bot.mpr qn) (degree_derivative_lt pn))
      (WithBot.add_lt_add_left (degree_ne_bot.mpr pn) (degree_derivative_lt qn))
  intro eq
  have same : derivative p*q-p*derivative q = C (n:E) * (p*q) := by
    apply transcendental_iff_injective.mp tr
    rw [map_sub,map_mul,map_mul,map_mul,map_mul,aeval_C,map_natCast]
    rw [(div_eq_iff (pow_ne_zero 2 hq)).mp eq]
    field_simp
    ring
  rw [same,degree_C_mul (Nat.cast_ne_zero.mpr hn.ne')] at drop
  exact (lt_irrefl _ drop)

omit [CharZero F] in
theorem fraction_slope_mem (lo : E ≤ T) (le : T ≤ H) (ht : t ∈ T)
    (hd : ∀ x ∈ E, d x ∈ H) (dt : d t - m ∈ H)
    (p q : E[X]) (hq : aeval t q ≠ 0) :
    d (aeval t p / aeval t q) - m *
      ((aeval t (derivative p) * aeval t q - aeval t p * aeval t (derivative q)) /
        (aeval t q)^2) ∈ H := by
  have coeff (r : E[X]) : d (aeval t r) - m * aeval t (derivative r) ∈ H := by
    convert add_mem (eval_correction (le ht) hd r)
      (mul_mem (le (eval_in lo ht (derivative r))) dt) using 1
    ring
  have qh := le (eval_in lo ht q)
  rw [deriv_div d _ _ hq]
  convert div_mem (sub_mem (mul_mem (coeff p) qh)
    (mul_mem (le (eval_in lo ht p)) (coeff q))) (pow_mem qh 2) using 1
  ring

omit [CharZero F] in
theorem rational_rates (lo : E ≤ T) (le : T ≤ H) (mz : m ∉ H) (ht : t ∈ T)
    (gen : ∀ S : IntermediateField ℂ F, E ≤ S → t ∈ S → T ≤ S)
    (hd : ∀ x ∈ E, d x ∈ H) (dt : d t - m ∈ H) (tr : Transcendental E t) :
    (∀ x ∈ T, ∃ y ∈ T, d x - m*y ∈ H) ∧
    (∀ n : ℕ, 0 < n → ∀ x ∈ T, x ≠ 0 → d x - m*((n:F)*x) ∉ H) := by
  have sub : T ≤ (IntermediateField.adjoin E {t}).restrictScalars ℂ := by
    apply gen
    · intro x hx
      exact (IntermediateField.adjoin E {t}).algebraMap_mem (⟨x,hx⟩ : E)
    · exact IntermediateField.mem_adjoin_simple_self E t
  have slope (x : F) (hx : x ∈ T) (nx : x ≠ 0) :
      ∃ y ∈ T, d x - m*y ∈ H ∧ ∀ n : ℕ, 0 < n → y ≠ (n:F)*x := by
    obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E (α := t) x).mp (sub hx)
    obtain ⟨hp,hq⟩ := div_ne_zero_iff.mp nx
    refine ⟨_,?_,fraction_slope_mem lo le ht hd dt p q hq,fraction_slope_ne tr p q hp hq⟩
    exact div_mem (sub_mem (mul_mem (eval_in lo ht _) (eval_in lo ht _))
      (mul_mem (eval_in lo ht _) (eval_in lo ht _))) (pow_mem (eval_in lo ht _) _)
  constructor
  · intro x hx
    by_cases nx : x = 0
    · exact ⟨0,zero_mem _,by rw [nx,Derivation.map_zero,mul_zero,sub_zero]; exact zero_mem _⟩
    obtain ⟨y,hy,dy,_⟩ := slope x hx nx
    exact ⟨y,hy,dy⟩
  · intro n hn x hx nx bad
    obtain ⟨y,hy,dy,ne⟩ := slope x hx nx
    have diff : m * (y - (n:F)*x) ∈ H := by
      convert sub_mem bad dy using 1
      ring
    apply mz
    have recovered := div_mem diff (le (sub_mem hy (mul_mem (T.natCast_mem n) hx)))
    rwa [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ne n hn))] at recovered

end QSR.Integration.Ord.AxisField
