import Core52

/-! Multiplying the derivation by the small parameter. The base ring may
differentiate into a larger ring, which need not be a field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 250000
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F}
    {A : Subring F} {t x y q c r : F}

theorem scale_closure {S : Set F} (lo : Subring.closure S ≤ A)
    (seeds : ∀ z ∈ S, t * d z ∈ A) :
    ∀ z ∈ Subring.closure S, t * d z ∈ A := by
  intro z hz
  refine Subring.closure_induction (p:=fun y _ => t * d y ∈ A) seeds ?_ ?_ ?_ ?_ ?_ hz
  · change t*d 0 ∈ A
    rw [Derivation.map_zero,mul_zero]
    exact A.zero_mem
  · change t*d 1 ∈ A
    rw [Derivation.map_one_eq_zero,mul_zero]
    exact A.zero_mem
  · intro a b _ _ da db
    rw [map_add,mul_add]
    exact A.add_mem da db
  · intro a _ da
    rw [map_neg,mul_neg]
    exact A.neg_mem da
  · intro a b ha hb da db
    have eq : t*d (a*b) = a*(t*d b) + b*(t*d a) := by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring
    rw [eq]
    exact A.add_mem (A.mul_mem (lo ha) db) (A.mul_mem (lo hb) da)

theorem scale_inv (hi : c⁻¹ ∈ A) (dc : t*d c ∈ A) : t*d (c⁻¹) ∈ A := by
  have eq : t*d (c⁻¹) = -(c⁻¹^2*(t*d c)) := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  rw [eq]
  exact A.neg_mem (A.mul_mem (A.pow_mem hi 2) dc)

theorem recover_rate (eq : d x + y = 0) (rel : t^3*x = q + c*r)
    (dt : d t ∈ A) (dy : t^4*y ∈ A) (hq : q ∈ A) (dq : t*d q ∈ A)
    (hc : c ∈ A) (dc : t*d c ∈ A) (hr : r ∈ A) (hi : c⁻¹ ∈ A) (nz : c ≠ 0) :
    t*d r ∈ A := by
  have lhs : t*d (t^3*x) = 3*d t*(t^3*x) - t^4*y := by
    simp only [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,
      smul_eq_mul,eq_neg_of_add_eq_zero_left eq]
    norm_num
    ring
  have three : (3:F) ∈ A := natCast_mem A 3
  have md : t*d (t^3*x) ∈ A := by
    rw [lhs,rel]
    exact A.sub_mem (A.mul_mem (A.mul_mem three dt) (A.add_mem hq (A.mul_mem hc hr))) dy
  have rhs : c*(t*d r) = t*d (t^3*x) - t*d q - (t*d c)*r := by
    rw [rel,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  have m := A.mul_mem hi (A.sub_mem (A.sub_mem md dq) (A.mul_mem dc hr))
  rwa [← rhs,← mul_assoc,inv_mul_cancel₀ nz,one_mul] at m

end QSR.Integration.Ord.AxisField.Lower
