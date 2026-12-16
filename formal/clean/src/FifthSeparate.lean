import FifthParams

/-! One nonconstant positive conic suffices to read off every coefficient.
The left and right degrees here are the degrees after clearing u^5. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Target QSR.LocalJet Polynomial Finset

def poly (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range n, Polynomial.C (f i) * Polynomial.X ^ i

theorem coeff_poly (n : ℕ) (f : ℕ → ℝ) (i : ℕ) (hi : i < n) :
    (poly n f).coeff i = f i := by
  simp [poly,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul_X_pow,hi,eq_comm]

def cleared (f g : ℕ → ℝ) (u v : ℝ) : ℝ :=
  (poly 8 f).eval u + v * (poly 7 g).eval u

theorem cleared_sum (f g : ℕ → ℝ) (u v : ℝ) :
    cleared f g u v = (∑ i ∈ range 8, f i * u^i) + v * ∑ i ∈ range 7, g i * u^i := by
  simp [cleared,poly,Polynomial.eval_finset_sum]

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem separate (pin : Pivot.PinneyCase m) (f g : ℕ → ℝ)
    (h : ∀ s, cleared f g (Pivot.X m s) (Pivot.Y m s) = 0) :
    (∀ i, i < 8 → f i = 0) ∧ (∀ i, i < 7 → g i = 0) := by
  obtain ⟨hf,hg⟩ := pin.independent (poly 8 f) (poly 7 g) h
  constructor
  · intro i hi
    rw [← coeff_poly 8 f i hi,hf,coeff_zero]
  · intro i hi
    rw [← coeff_poly 7 g i hi,hg,coeff_zero]

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
