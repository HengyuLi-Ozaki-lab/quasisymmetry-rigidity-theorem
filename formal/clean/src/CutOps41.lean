import Cut41

/-! Algebra and differentiation of vertical errors. The differential
bound for ell is recovered from the angular test. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber.Cut
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    {f : Fiber d k j} {n m p : ℕ} {x y : F}

theorem bound (h : f.Cut n x) : f.W (n+1) x := by
  induction h with
  | low h => exact h.up (Nat.le_succ _)
  | slope h => simpa only [Nat.add_comm] using W.rad.mul h
  | @angle i z h => simpa only [show 2+i=i+1+1 by omega] using W.jerk.mul h
  | add _ _ a b => exact a.add b

theorem up (h : f.Cut n x) (le : n ≤ m) : f.Cut m x := by
  rcases le.eq_or_lt with rfl|lt
  · exact h
  · exact low (h.bound.up lt)

theorem mul (a : f.Cut n x) (b : f.W p y) : f.Cut (n+p) (x*y) := by
  induction a with
  | low h => exact low (h.mul b)
  | slope h => rw [mul_assoc]; exact slope (h.mul b)
  | @angle i z h =>
    rw [mul_assoc,show i+1+p=i+p+1 by omega]
    exact angle (h.mul b)
  | add _ _ ih ig => rw [add_mul]; exact ih.add ig

theorem right (h : f.Cut n x) (hy : y ∈ layer d k j 1) : f.Cut n (x*y) :=
  h.mul (W.base hy)

theorem left (hx : x ∈ layer d k j 1) (h : f.Cut n y) : f.Cut n (x*y) := by
  rw [mul_comm]
  exact h.right hx

theorem neg (h : f.Cut n x) : f.Cut n (-x) := by
  simpa only [neg_one_mul] using left (neg_mem (one_mem (layer d k j 1))) h

theorem sub (a : f.Cut n x) (b : f.Cut n y) : f.Cut n (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem div (h : f.Cut n x) (hy : y ∈ layer d k j 1) : f.Cut n (x/y) := by
  rw [div_eq_mul_inv]
  exact h.right (inv_mem hy)

theorem rate (h : f.Cut n x) (ds : f.W 1 (d f.s))
    (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N)) : f.Cut (n+1) (d x) := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have dl : f.Cut 2 (d f.ell) := by
    have term : f.Cut 2 (2*f.s*f.ell/f.N) := by
      rw [mul_assoc]
      exact (left two (slope W.jerk)).div f.Nz_mem.1
    simpa only [add_sub_cancel_right] using (low hr).sub term
  induction h with
  | low hw => exact low (hw.rate ds dl.bound)
  | slope hw =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (slope (hw.rate ds dl.bound)).add (low (hw.mul ds))
  | @angle i z hw =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm z]
    exact (angle (hw.rate ds dl.bound)).add
      (by simpa only [show 2+i=i+1+1 by omega] using dl.mul hw)
  | add _ _ a b => rw [Derivation.map_add]; exact a.add b

end QSR.Integration.Ord.AxisField.Fiber.Cut
