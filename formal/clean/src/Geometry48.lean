import GeometryCancel48

/-! Formal differentiation of the free weight-four radial numerator.
No equation of the field or relation on the remaining jets is assumed.
The asserted derivatives are derivatives of these leading forms alone. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5000

variable {F : Type} [Field F] [Algebra ℂ F] (d : Derivation ℂ F F)

theorem derivative_numeral (n : ℕ) [n.AtLeastTwo] :
    d (OfNat.ofNat n : F) = 0 := d.map_natCast n

theorem geometric_rate_den (k a : F) (hk : k ≠ 0) (ha : a ≠ 0) (da : d a = 0)
    (n : ℕ) (r q : F) (eq : k*d r - ((n+1:ℕ):F)*d k*r = q) :
    d (r/(a*k^(n+1))) = q/(a*k^(n+2)) := by
  rw [deriv_div d _ _ (mul_ne_zero ha (pow_ne_zero _ hk)),Derivation.leibniz,
    Derivation.leibniz_pow,da,smul_zero,add_zero,Nat.add_sub_cancel,
    nsmul_eq_mul,smul_eq_mul,smul_eq_mul,← eq,pow_succ k (n+1),pow_succ k n]
  have kn := pow_ne_zero n hk
  field_simp
  ring

theorem geometric_r_first (k j a : F) (hk : k ≠ 0) (ha : a ≠ 0) (da : d a = 0) :
    d (geomR0 k (d k) (d (d k)) (d (d (d k)))
      (d j) (d (d j)) (d (d (d j))) a) =
    geomDR0 k (d k) (d (d k)) (d (d (d k))) (d (d (d (d k))))
      (d j) (d (d j)) (d (d (d j))) (d (d (d (d j)))) a := by
  apply geometric_rate_den d k a hk ha da 3
  simp only [geomR0N,geomDR0N,map_sub,Derivation.map_add,Derivation.leibniz,
    Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    derivative_numeral d 2, derivative_numeral d 4, derivative_numeral d 8,
    derivative_numeral d 12, derivative_numeral d 40, derivative_numeral d 56,
    zero_mul,mul_zero,add_zero,zero_add,Nat.reduceSub,Nat.reduceAdd,Nat.cast_ofNat]
  ring

theorem geometric_r_next (k j a : F) (hk : k ≠ 0) (ha : a ≠ 0) (da : d a = 0) :
    d (geomDR0 k (d k) (d (d k)) (d (d (d k))) (d (d (d (d k))))
      (d j) (d (d j)) (d (d (d j))) (d (d (d (d j)))) a) =
    geomDDR0 k (d k) (d (d k)) (d (d (d k))) (d (d (d (d k)))) (d (d (d (d (d k)))))
      (d j) (d (d j)) (d (d (d j))) (d (d (d (d j)))) (d (d (d (d (d j))))) a := by
  apply geometric_rate_den d k a hk ha da 4
  simp only [geomDR0N,geomDDR0N,map_sub,Derivation.map_add,Derivation.leibniz,
    Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    derivative_numeral d 2, derivative_numeral d 4, derivative_numeral d 6,
    derivative_numeral d 8, derivative_numeral d 20, derivative_numeral d 24,
    derivative_numeral d 44, derivative_numeral d 72, derivative_numeral d 128,
    derivative_numeral d 160, derivative_numeral d 328,
    zero_mul,mul_zero,add_zero,zero_add,Nat.reduceSub,Nat.reduceAdd,Nat.cast_ofNat]
  ring

theorem geometric_cancel_differential [CharZero F]
    (k j a : F) (hk : k ≠ 0) (ha : a ≠ 0) (da : d a = 0) :
    let R := geomR0 k (d k) (d (d k)) (d (d (d k))) (d j) (d (d j)) (d (d (d j))) a
    geomJ0 k (d k) (d (d k)) (d (d (d k))) (d (d (d (d k)))) (d (d (d (d (d k)))))
      (d j) (d (d j)) (d (d (d j))) (d (d (d (d j)))) (d (d (d (d (d j))))) a =
      geomC2 k (d j) a * d (d R) + geomC1 k (d k) (d j) (d (d j)) a * d R +
      geomC0 k (d k) (d (d k)) (d j) (d (d j)) (d (d (d j))) a * R := by
  dsimp only
  rw [geometric_r_first d k j a hk ha da,geometric_r_next d k j a hk ha da]
  exact geometric_cancel k _ _ _ _ _ _ _ _ _ _ a hk ha

end QSR.Integration.Ord.AxisField.Fast
