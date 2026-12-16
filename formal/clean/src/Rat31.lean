import Assembly30

/-! Weight grading on the actual A6 jet space. Every division has
a weight-zero denominator nonvanishing on the curvature chart. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open Lead

inductive Rat : ℕ → (Jet → ℝ) → Prop where
  | const (v : ℝ) : Rat 0 (fun _ => v)
  | k : Rat 0 (fun t => Lead.k t.1)
  | j : Rat 0 (fun t => Lead.j t.1)
  | d : Rat 0 (fun t => Lead.d t.1)
  | e : Rat 0 (fun t => Lead.e t.1)
  | i : Rat 1 (fun t => Lead.i t.1)
  | f : Rat 1 (fun t => Lead.f t.1)
  | x : Rat 2 (fun t => t.2.1)
  | y : Rat 2 (fun t => t.2.2)
  | up {n m : ℕ} {f : Jet → ℝ} (a : Rat n f) (le : n ≤ m) : Rat m f
  | add {n : ℕ} {f g : Jet → ℝ} (a : Rat n f) (b : Rat n g) : Rat n (fun t => f t + g t)
  | sub {n : ℕ} {f g : Jet → ℝ} (a : Rat n f) (b : Rat n g) : Rat n (fun t => f t - g t)
  | neg {n : ℕ} {f : Jet → ℝ} (a : Rat n f) : Rat n (fun t => -f t)
  | mul {n m : ℕ} {f g : Jet → ℝ} (a : Rat n f) (b : Rat m g) : Rat (n+m) (fun t => f t * g t)
  | div {n : ℕ} {f g : Jet → ℝ} (a : Rat n f) (b : Rat 0 g) (nz : ∀ t, Lead.k t.1 ≠ 0 → g t ≠ 0) :
      Rat n (fun t => f t / g t)
  | congr {n : ℕ} {f g : Jet → ℝ} (a : Rat n f) (e : ∀ t, Lead.k t.1 ≠ 0 → f t = g t) : Rat n g

namespace Rat
variable {u v : Jet → ℝ} {n : ℕ}
theorem pow (a : Rat 0 u) (m : ℕ) : Rat 0 (fun x => u x ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul a

theorem div_const (a : Rat n u) (c : ℝ) : Rat n (fun x => u x / c) := by
  simp only [div_eq_mul_inv]
  exact a.mul (const _)

theorem inv (a : Rat 0 u) (h : ∀ x, Lead.k x.1 ≠ 0 → u x ≠ 0) :
    Rat 0 (fun x => (u x)⁻¹) := by
  simpa only [one_div] using (const 1).div a h

theorem left (a : Rat 0 u) (b : Rat n v) : Rat n (fun t => u t*v t) := by
  simpa only [zero_add] using a.mul b

theorem fixed (c : ℝ) : Rat n (fun _ => c) := (const c).up (Nat.zero_le _)

theorem div_c_mul (a : Rat n u) (c : ℝ) (b : Rat 0 v)
    (h : ∀ t, Lead.k t.1 ≠ 0 → v t ≠ 0) : Rat n (fun t => u t / (c*v t)) := by
  simp only [← div_div]
  exact (a.div_const c).div b h

end Rat

def Vector (w : Jet → Jet) : Prop :=
  Rat 1 (fun t => Lead.k (w t).1) ∧ Rat 1 (fun t => Lead.j (w t).1) ∧
  Rat 1 (fun t => Lead.d (w t).1) ∧ Rat 1 (fun t => Lead.e (w t).1) ∧
  Rat 2 (fun t => Lead.i (w t).1) ∧ Rat 2 (fun t => Lead.f (w t).1) ∧
  Rat 3 (fun t => (w t).2.1) ∧ Rat 3 (fun t => (w t).2.2)

end QSR.Integration.Ord.JetWeight
