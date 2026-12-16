import Dimension17

/-! Differentiate a polynomial before evaluating it in the physical
fraction field. The coefficient field need not be a differential field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Polynomial
variable {F : Type*} [Field F] [Algebra ℂ F] {E M : IntermediateField ℂ F}
  {z : F} {d : Derivation ℂ F F}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 280000

theorem eval_in (h : E ≤ M) (hz : z ∈ M) (p : E[X]) :
    aeval z p ∈ M := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact h a.2
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul,aeval_C,map_pow,aeval_X]
    exact mul_mem (h a.2) (pow_mem hz _)

theorem eval_correction (hz : z ∈ M) (hd : ∀ x ∈ E, d x ∈ M) (p : E[X]) :
    d (aeval z p) - aeval z (derivative p) * d z ∈ M := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
    exact hd _ a.2
  | add p q hp hq =>
    rw [map_add,Derivation.map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul (aeval z) _ X,map_mul (aeval z) (derivative _) X,
      aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    convert mul_mem hz ih using 1
    ring

theorem algebraic_derivative (h : E ≤ M) (hd : ∀ x ∈ E, d x ∈ M)
    (hz : z ∈ M) (alg : IsAlgebraic E z) : d z ∈ M := by
  have ev := minpoly.aeval E z
  have nz := (minpoly.irreducible alg.isIntegral).separable.aeval_derivative_ne_zero ev
  have top := eval_correction hz hd (minpoly E z)
  rw [ev,Derivation.map_zero,zero_sub,neg_mem_iff] at top
  have test := div_mem top (eval_in h hz (derivative (minpoly E z)))
  rwa [mul_div_cancel_left₀ _ nz] at test

variable (d : Derivation ℂ F F) (x y : F)

def Acceleration (n : ℕ) : Prop :=
  IsAlgebraic (layer d x y n) (d^[n+1] x) ∧ IsAlgebraic (layer d x y n) (d^[n+1] y)

theorem stabilizes {n : ℕ} (alg : Acceleration d x y n) :
    generated d x y = layer d x y (n+1) := by
  have inL := pair_mem d x y (le_refl (n+1))
  have rise (t : F) (ht : t ∈ layer d x y n) := deriv_layer d x y ht
  have le := layers_mono d x y (Nat.le_succ n)
  apply closed_layer
  · rw [Function.iterate_succ_apply']
    exact algebraic_derivative le rise inL.1 alg.1
  · rw [Function.iterate_succ_apply']
    exact algebraic_derivative le rise inL.2 alg.2

end QSR.Integration.Ord.AxisField
