import QSR.CircleElimination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transverse homogeneous Taylor polynomials of an actual scalar displacement in
physical cylindrical coordinates. Coefficient recovery is algebraic even before
any smoothness hypothesis on the displacement itself. -/
noncomputable section

namespace QSR.TokamakTaylor

abbrev Cyl := ℝ × (ℝ × ℝ)

def ex : Cyl := (0, (1, 0))
def ey : Cyl := (0, (0, 1))
def et : Cyl := (1, (0, 0))

def dir (v : Cyl) (f : Cyl → ℝ) (x : Cyl) : ℝ := fderiv ℝ f x v

/-- Ordinary two-variable Taylor coefficient at an axis mark. -/
def coefficient (f : Cyl → ℝ) (φ : ℝ) (i j : ℕ) : ℝ :=
  (((dir ex)^[i]) (((dir ey)^[j]) f)) (φ, (0, 0)) /
    (i.factorial : ℝ) / (j.factorial : ℝ)

/-- Degree-j ordinary transverse Taylor polynomial based at the axis mark φ. -/
def transverseTerm (j : ℕ) (f : Cyl → ℝ) (φ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), coefficient f φ i (j-i) * p.1^i * p.2^(j-i)

/-- The degree-zero and degree-one cases identify the actual chart base jets. -/
theorem transverseTerm_zero_apply (f : Cyl → ℝ) (φ : ℝ) (p : ℝ × ℝ) :
    transverseTerm 0 f φ p = f (φ,(0,0)) := by
  simp [transverseTerm, coefficient]

theorem transverseTerm_one_apply (f : Cyl → ℝ) (φ : ℝ) (p : ℝ × ℝ) :
    transverseTerm 1 f φ p =
      dir ex f (φ,(0,0)) * p.1 + dir ey f (φ,(0,0)) * p.2 := by
  simp [transverseTerm, coefficient, Finset.sum_range_succ, add_comm]

theorem transverseTerm_homogeneous (j : ℕ) (f : Cyl → ℝ) :
    QSR.CircleElimination.Homogeneous j (transverseTerm j f) := by
  intro φ t x y
  simp only [transverseTerm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i + (j-i) = j := by
    have := Finset.mem_range.mp hi
    omega
  rw [mul_pow, mul_pow]
  calc
    _ = (t^i * t^(j-i)) * (coefficient f φ i (j-i) * x^i * y^(j-i)) := by ring
    _ = _ := by rw [← pow_add, hij]

/-- In the transverse plane the Taylor polynomial is smooth of all orders. -/
theorem transverseTerm_contDiff (j : ℕ) (f : Cyl → ℝ) (φ : ℝ) :
    ContDiff ℝ ⊤ (transverseTerm j f φ) := by
  unfold transverseTerm
  apply ContDiff.sum
  intro i _
  exact ((contDiff_const.mul (contDiff_fst.pow i)).mul (contDiff_snd.pow (j-i)))

theorem transverseTerm_differentiable (j : ℕ) (f : Cyl → ℝ) (φ : ℝ) :
    Differentiable ℝ (transverseTerm j f φ) :=
  (transverseTerm_contDiff j f φ).differentiable (by simp)

theorem transverseTerm_contDiff_two (j : ℕ) (f : Cyl → ℝ) (φ : ℝ) :
    ContDiff ℝ 2 (transverseTerm j f φ) :=
  (transverseTerm_contDiff j f φ).of_le (by simp)

/-- Vanishing of every homogeneous polynomial kills every Cartesian-normal mixed
partial, in the indicated order of differentiation, at every point of the axis. -/
theorem derivatives_zero_of_terms_zero {f : Cyl → ℝ} (hz : ∀ j, transverseTerm j f = 0)
    (i j : ℕ) (φ : ℝ) : (((dir ex)^[i]) (((dir ey)^[j]) f)) (φ,(0,0)) = 0 := by
  let n := i+j
  let p : Polynomial ℝ := ∑ k ∈ Finset.range (n+1),
    Polynomial.C (coefficient f φ k (n-k)) * Polynomial.X^k
  have zero_poly : p = 0 := by
    apply Polynomial.funext
    intro x
    have h := congrFun (congrFun (hz n) φ) (x,1)
    simpa [p, transverseTerm, Polynomial.eval_finset_sum] using h
  have h := congrArg (fun q : Polynomial ℝ => q.coeff i) zero_poly
  have hi : i ∈ Finset.range (n+1) := by simp [n]; omega
  have hcoef : coefficient f φ i j = 0 := by
    simpa [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hi, n]
      using h
  simpa [coefficient, Nat.factorial_ne_zero] using hcoef

#print axioms transverseTerm_zero_apply
#print axioms transverseTerm_one_apply
#print axioms transverseTerm_homogeneous
#print axioms transverseTerm_contDiff
#print axioms transverseTerm_differentiable
#print axioms transverseTerm_contDiff_two
#print axioms derivatives_zero_of_terms_zero

end QSR.TokamakTaylor
