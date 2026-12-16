import Boundary26

/-! Conversion of the unnormalized Laurent derivatives. For t = mN/s
the prefactor in B₀ is c t², with c = a s⁴/(4 k²). At the boundary
s and m are constant and the evolution is m times differentiation in t.
We keep the factor X² inside each formal differentiation and prove the
triangular formula before cancelling any leading coefficient. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Polynomial
variable {K : Type*} [Field K]

theorem boundary_next (σ : K) (p : Polynomial K) (j : ℕ) :
    boundaryIter σ p (j+1) = boundaryStep σ (boundaryIter σ p j) := by
  rw [boundaryIter,Function.iterate_succ_apply',boundaryIter]

theorem boundary_X (σ : K) (p : Polynomial K) (j : ℕ) :
    boundaryIter σ (X*p) j = X * boundaryIter σ p j +
      (j : Polynomial K) * boundaryIter σ p (j-1) := by
  induction j with
  | zero => simp [boundaryIter]
  | succ j ih =>
    rw [boundary_next,ih,boundary_next σ p j,Nat.succ_sub_one]
    have e : (j : Polynomial K) * boundaryStep σ (boundaryIter σ p (j-1)) =
        (j : Polynomial K) * boundaryIter σ p j := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one,boundary_next]
    unfold boundaryStep at e ⊢
    rw [derivative_add,derivative_mul,derivative_X,derivative_mul,
      derivative_natCast,Nat.cast_succ]
    linear_combination e

theorem boundary_X_sq (σ : K) (p : Polynomial K) (j : ℕ) :
    boundaryIter σ (X^2*p) j = X^2 * boundaryIter σ p j +
      2 * (j : Polynomial K) * X * boundaryIter σ p (j-1) +
      (j : Polynomial K) * (↑(j-1 : ℕ) : Polynomial K) * boundaryIter σ p (j-2) := by
  rw [pow_two,mul_assoc,boundary_X,boundary_X σ p j,boundary_X σ p (j-1),
      Nat.sub_sub]
  ring

/-- j-th derivative of the raw weighted residual along the boundary flow. -/
def boundaryRaw (c m t z y A B C : K) (j : ℕ) : K :=
  let X := (Polynomial.X : Polynomial K)
  c * m^j * (z * eval t (boundaryIter 1 (X^2 * (X^2 + 2*X - 5)) j) +
    eval t (boundaryIter 0 (X^2 * (Polynomial.C A * X + Polynomial.C B)) j) +
    y * eval t (boundaryIter (-1) (X^2 * (X^3 - 6*X^2 - X + 16)) j) +
    C * eval t (boundaryIter (-1) (X^2 * 1) j))

theorem boundary_triangle (c m t z y A B C : K) (j : ℕ) :
    boundaryRaw c m t z y A B C j =
      c * m^j * (t^2 * boundaryDerivative t z y A B C j +
        2 * j * t * boundaryDerivative t z y A B C (j-1) +
        j * (↑(j-1 : ℕ) : K) * boundaryDerivative t z y A B C (j-2)) := by
  simp only [boundaryRaw,boundaryDerivative,boundary_X_sq,eval_add,eval_mul,eval_pow,
    eval_X,eval_natCast,eval_ofNat]
  ring

variable {m t z y A B C c : K}

/-- The equivalence holds at every finite order, including order zero. -/
theorem boundary_raw_iff (hc : c ≠ 0) (hm : m ≠ 0) (ht : t ≠ 0) (d : ℕ) :
    (∀ j : ℕ, j ≤ d → boundaryRaw c m t z y A B C j = 0) ↔
    (∀ j : ℕ, j ≤ d → boundaryDerivative t z y A B C j = 0) := by
  constructor
  · intro raw j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have e := raw j hj
      rw [boundary_triangle] at e
      have eq := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hc (pow_ne_zero j hm))
      apply mul_left_cancel₀ (pow_ne_zero 2 ht)
      rw [mul_zero]
      match j with
      | 0 => simpa only [Nat.cast_zero,mul_zero,zero_mul,add_zero] using eq
      | 1 =>
        rw [ih 0 (by decide) (by omega),mul_zero,add_zero] at eq
        simpa using eq
      | j+2 =>
        rw [ih (j+2-1) (by omega) (by omega),ih (j+2-2) (by omega) (by omega)] at eq
        simpa only [mul_zero,add_zero] using eq
  · intro norm j hj
    rw [boundary_triangle,norm j hj,norm (j-1) (by omega),norm (j-2) (by omega)]
    ring

/-- Vanishing through order five before dividing by the moving weight.
The scalar c absorbs the fixed part of the prefactor. -/
def BoundaryJets (m t z y A B C : K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ t ≠ 0 ∧ ∀ j : ℕ, j ≤ 5 → boundaryRaw c m t z y A B C j = 0

theorem BoundaryJets.of_triangle (hc : c ≠ 0) (ht : t ≠ 0)
    (eq : ∀ j : ℕ, j ≤ 5 →
      c * m^j * (t^2 * boundaryDerivative t z y A B C j +
        2 * j * t * boundaryDerivative t z y A B C (j-1) +
        j * (↑(j-1 : ℕ) : K) * boundaryDerivative t z y A B C (j-2)) = 0) :
    BoundaryJets m t z y A B C :=
  ⟨c,hc,ht,fun j hj => (boundary_triangle ..).trans (eq j hj)⟩

theorem BoundaryJets.exclude [CharZero K] (j : BoundaryJets m t z y A B C) (hm : m ≠ 0)
    (hz : z ≠ 0) : False := by
  obtain ⟨c,hc,ht,raw⟩ := j
  exact boundary_exclude hz ((boundary_raw_iff hc hm ht 5).mp raw)

end QSR.Integration.Ord.AxisField
