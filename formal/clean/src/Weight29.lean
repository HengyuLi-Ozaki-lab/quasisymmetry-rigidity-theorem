import Assembly27

/-! Filtered polynomial expressions over the measured first-jet field.
Weights are upper bounds and no algebraic independence is imposed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

inductive W : ℕ → F → Prop
  | base {x : F} (mem : x ∈ layer d k j 1) : W 0 x
  | rad : W 1 f.s
  | turn : W 1 f.m
  | jerk : W 2 f.ell
  | up {a b : ℕ} {x : F} (h : W a x) (le : a ≤ b) : W b x
  | add {a : ℕ} {x y : F} (hx : W a x) (hy : W a y) : W a (x+y)
  | mul {a b : ℕ} {x y : F} (hx : W a x) (hy : W b y) : W (a+b) (x*y)

namespace W
variable {f} {x y : F} {a b : ℕ}

theorem left (hx : x ∈ layer d k j 1) (hy : f.W a y) : f.W a (x*y) := by
  simpa only [zero_add] using (base hx).mul hy

theorem right (hx : f.W a x) (hy : y ∈ layer d k j 1) : f.W a (x*y) :=
  hx.mul (base hy)

theorem neg (hx : f.W a x) : f.W a (-x) := by
  simpa only [neg_one_mul] using left (neg_mem (one_mem (layer d k j 1))) hx

theorem sub (hx : f.W a x) (hy : f.W a y) : f.W a (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem div (hx : f.W a x) (hy : y ∈ layer d k j 1) : f.W a (x/y) := by
  simpa only [div_eq_mul_inv] using hx.right (inv_mem hy)

theorem of_mem (hx : x ∈ layer d k j 1) : f.W a x :=
  (base hx).up (Nat.zero_le a)

end W
end QSR.Integration.Ord.AxisField.Fiber
