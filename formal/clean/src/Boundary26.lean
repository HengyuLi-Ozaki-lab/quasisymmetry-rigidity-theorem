import Assembly19

/-! Boundary test in characteristic zero for the ordinary first-jet fiber.
The Laurent residual and its leading derivatives are inputs to the test.
No valuation or hypothesis about the size of a fiber is used here. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
variable {K : Type*} [Field K]

/-- Clear the denominators of a Bézout identity for minors 12 and 13.
These are the signed determinants with the first column on the left. -/
theorem boundary_bezout (t : K) :
    (1100599224*t^2 - 240400050*t - 23291558488) *
      ((2*t^2 + 14*t + 8)*(-3*t^2 + 30*t - 53) -
       (3*t^2 - 24*t + 29)*(2*t^2 + 18*t + 22)) +
    (-275149806*t^3 + 128887464*t^2 + 12715271207*t - 4599618181) *
      ((2*t^2 + 14*t + 8)*(3*t^2 - 36*t + 83) -
       (3*t^2 - 24*t + 29)*(2*t^2 + 22*t + 40)) = 27017045732032 := by
  ring

private theorem boundary_minor {a b c d z y : K}
    (r : a*z + b*y = 0) (s : c*z + d*y = 0) (nz : ¬(z = 0 ∧ y = 0)) :
    a*d - b*c = 0 := by
  by_cases hz : z = 0
  · have hy : y ≠ 0 := fun e => nz ⟨hz,e⟩
    apply mul_right_cancel₀ hy
    linear_combination a * s - c * r
  · apply mul_right_cancel₀ hz
    linear_combination d * r - b * s

theorem boundary_matrix [CharZero K] {t z y : K}
    (h₂ : (2*t^2 + 14*t + 8)*z + (3*t^2 - 24*t + 29)*y = 0)
    (h₃ : (2*t^2 + 18*t + 22)*z + (-3*t^2 + 30*t - 53)*y = 0)
    (h₄ : (2*t^2 + 22*t + 40)*z + (3*t^2 - 36*t + 83)*y = 0) :
    z = 0 ∧ y = 0 := by
  by_contra nz
  have eq := boundary_bezout t
  rw [boundary_minor h₂ h₃ nz,boundary_minor h₂ h₄ nz,mul_zero,mul_zero,add_zero] at eq
  exact (by norm_num : (27017045732032 : K) ≠ 0) eq.symm

/-- For a factor with logarithmic derivative σ and a polynomial p(t),
retain that factor and replace p by p' + σp at each differentiation. -/
def boundaryStep (σ : K) (p : Polynomial K) : Polynomial K :=
  Polynomial.derivative p + Polynomial.C σ * p

def boundaryIter (σ : K) (p : Polynomial K) (n : ℕ) : Polynomial K :=
  (boundaryStep σ)^[n] p

/-- The normalized residual has z' = z, y' = -y and C' = -C.
Here y = (s/m)/z, A = 64i, B = -8(6Sk²+7i), C = 4k⁶/(a²z).
All coefficients other than the three exponential factors stay constant. -/
def boundaryDerivative (t z y A B C : K) (j : ℕ) : K :=
  let X := (Polynomial.X : Polynomial K)
  z * Polynomial.eval t (boundaryIter 1 (X^2 + 2*X - 5) j) +
    Polynomial.eval t (boundaryIter 0 (Polynomial.C A * X + Polynomial.C B) j) +
    y * Polynomial.eval t (boundaryIter (-1) (X^3 - 6*X^2 - X + 16) j) +
    C * Polynomial.eval t (boundaryIter (-1) 1 j)

theorem boundary_value (t z y A B C : K) :
    boundaryDerivative t z y A B C 0 =
      z*(t^2 + 2*t - 5) + A*t + B + y*(t^3 - 6*t^2 - t + 16) + C := by
  norm_num [boundaryDerivative,boundaryIter,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_pow]
  ring

set_option maxHeartbeats 2000000 in
theorem boundary_row2 (t z y A B C : K) :
    boundaryDerivative t z y A B C 2 + boundaryDerivative t z y A B C 3 =
      (2*t^2 + 14*t + 8)*z + (3*t^2 - 24*t + 29)*y := by
  norm_num [boundaryDerivative,boundaryIter,Function.iterate_succ_apply',
    boundaryStep,Polynomial.derivative_X_pow,Polynomial.derivative_mul,
    Polynomial.derivative_sub,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow]
  ring

set_option maxHeartbeats 2000000 in
theorem boundary_row3 (t z y A B C : K) :
    boundaryDerivative t z y A B C 3 + boundaryDerivative t z y A B C 4 =
      (2*t^2 + 18*t + 22)*z + (-3*t^2 + 30*t - 53)*y := by
  norm_num [boundaryDerivative,boundaryIter,Function.iterate_succ_apply',
    boundaryStep,Polynomial.derivative_X_pow,Polynomial.derivative_mul,
    Polynomial.derivative_sub,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow]
  ring

set_option maxHeartbeats 2000000 in
theorem boundary_row4 (t z y A B C : K) :
    boundaryDerivative t z y A B C 4 + boundaryDerivative t z y A B C 5 =
      (2*t^2 + 22*t + 40)*z + (3*t^2 - 36*t + 83)*y := by
  norm_num [boundaryDerivative,boundaryIter,Function.iterate_succ_apply',
    boundaryStep,Polynomial.derivative_X_pow,Polynomial.derivative_mul,
    Polynomial.derivative_sub,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow]
  ring

/-- Only the four derivatives of orders two through five are required. -/
theorem boundary_kernel [CharZero K] {t z y A B C : K}
    (jets : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → boundaryDerivative t z y A B C j = 0) :
    z = 0 ∧ y = 0 := by
  apply boundary_matrix (t:=t)
  · rw [← boundary_row2 t z y A B C,jets 2 (by decide) (by decide),
      jets 3 (by decide) (by decide),add_zero]
  · rw [← boundary_row3 t z y A B C,jets 3 (by decide) (by decide),
      jets 4 (by decide) (by decide),add_zero]
  · rw [← boundary_row4 t z y A B C,jets 4 (by decide) (by decide),
      jets 5 (by decide) (by decide),add_zero]

theorem boundary_exclude [CharZero K] {t z y A B C : K} (hz : z ≠ 0)
    (jets : ∀ j : ℕ, j ≤ 5 → boundaryDerivative t z y A B C j = 0) : False :=
  hz (boundary_kernel (fun j _ hj => jets j hj)).1

/-- At s = 0 take y = N/z and c = a m⁴ N⁴/(4k²), with m nonzero.
The two summands evolve at opposite rates along the boundary derivation. -/
theorem boundary_zero_slope [CharZero K] {z y m c : K}
    (hz : z ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    (v : c * (y + z) = 0) (d : c * m * (z - y) = 0) : False := by
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (mul_ne_zero hc hm))
  have sm := (mul_eq_zero.mp v).resolve_left hc
  rw [← eq,← two_mul] at sm
  exact (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hz) sm

end QSR.Integration.Ord.AxisField
