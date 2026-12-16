import Ordinary14

/-! Rational functions of the jet on the open curvature chart. -/
noncomputable section
namespace QSR.Integration.Ord.JetRat
open Lead

inductive Rat : (Jet → ℝ) → Prop where
  | const (v : ℝ) : Rat (fun _ => v)
  | k : Rat (fun t => Lead.k t.1)
  | j : Rat (fun t => Lead.j t.1)
  | d : Rat (fun t => Lead.d t.1)
  | e : Rat (fun t => Lead.e t.1)
  | i : Rat (fun t => Lead.i t.1)
  | f : Rat (fun t => Lead.f t.1)
  | x : Rat (fun t => t.2.1)
  | y : Rat (fun t => t.2.2)
  | add {f g : Jet → ℝ} (a : Rat f) (b : Rat g) : Rat (fun t => f t + g t)
  | sub {f g : Jet → ℝ} (a : Rat f) (b : Rat g) : Rat (fun t => f t - g t)
  | neg {f : Jet → ℝ} (a : Rat f) : Rat (fun t => -f t)
  | mul {f g : Jet → ℝ} (a : Rat f) (b : Rat g) : Rat (fun t => f t * g t)
  | div {f g : Jet → ℝ} (a : Rat f) (b : Rat g) (nz : ∀ t, Lead.k t.1 ≠ 0 → g t ≠ 0) :
      Rat (fun t => f t / g t)
  | congr {f g : Jet → ℝ} (a : Rat f) (e : ∀ t, Lead.k t.1 ≠ 0 → f t = g t) : Rat g

namespace Rat
variable {u v : Jet → ℝ}
theorem pow (a : Rat u) (n : ℕ) : Rat (fun x => u x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul a

theorem div_const (a : Rat u) (c : ℝ) : Rat (fun x => u x / c) := by
  simp only [div_eq_mul_inv]
  exact a.mul (const _)

theorem inv (a : Rat u) (n : ∀ x, Lead.k x.1 ≠ 0 → u x ≠ 0) :
    Rat (fun x => (u x)⁻¹) := by
  simpa only [one_div] using (const 1).div a n
end Rat

def Vector (w : Jet → Jet) : Prop :=
  Rat (fun t => Lead.k (w t).1) ∧ Rat (fun t => Lead.j (w t).1) ∧
  Rat (fun t => Lead.d (w t).1) ∧ Rat (fun t => Lead.e (w t).1) ∧
  Rat (fun t => Lead.i (w t).1) ∧ Rat (fun t => Lead.f (w t).1) ∧
  Rat (fun t => (w t).2.1) ∧ Rat (fun t => (w t).2.2)

end QSR.Integration.Ord.JetRat
