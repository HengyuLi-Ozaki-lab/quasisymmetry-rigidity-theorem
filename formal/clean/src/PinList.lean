import PinCheck
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Low-degree-first polynomial arithmetic. The list computations use
natural numbers. Only the input/output boundaries reduce modulo 23. -/
namespace QSR.Pin
open Polynomial
noncomputable section

def integral : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => C a + X * integral as

def reduced : List ℕ → (ZMod 23)[X]
  | [] => 0
  | a :: as => C (a : ZMod 23) + X * reduced as

def π : ℤ →+* ZMod 23 := Int.castRingHom _

def residue (z : ℤ) : ℕ := (z % (23:ℕ)).toNat

def reduce (zs : List ℤ) := zs.map residue

theorem map_residue (z : ℤ) : (residue z : ZMod 23) = π z := by
  have h : 0 ≤ z % (23:ℕ) := Int.emod_nonneg _ (by decide)
  unfold residue
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, ZMod.intCast_mod]
  rfl

theorem integral_map (zs : List ℤ) : (integral zs).map π = reduced (reduce zs) := by
  induction zs with
  | nil => simp [integral,reduce,reduced]
  | cons z zs ih =>
    change (C z + X * integral zs).map π = C (residue z : ZMod 23) + X * reduced (reduce zs)
    rw [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,map_residue,ih]

def top : List ℤ → ℤ
  | [] => 0
  | x :: xs => if xs.isEmpty then x else top xs

theorem leading (zs : List ℤ) (hn : top zs ≠ 0) :
    (integral zs).leadingCoeff = top zs := by
  induction zs with
  | nil => exact (hn rfl).elim
  | cons z zs ih =>
    cases zs with
    | nil => rw [integral, integral, mul_zero, add_zero, leadingCoeff_C]; rfl
    | cons y ys =>
      change top (y :: ys) ≠ 0 at hn
      have ih' := ih hn
      have ne : integral (y :: ys) ≠ 0 := by
        intro eq
        exact hn (by rw [← ih',eq,leadingCoeff_zero])
      have lt : (C z).degree < (X * integral (y :: ys)).degree := by
        apply lt_of_le_of_lt degree_C_le
        rw [degree_mul,degree_X, degree_eq_natDegree ne]
        exact lt_of_lt_of_le (by exact zero_lt_one)
          (le_add_of_nonneg_right (by exact WithBot.coe_le_coe.mpr (Nat.zero_le _)))
      rw [integral,leadingCoeff_add_of_degree_lt lt,leadingCoeff_mul,leadingCoeff_X,one_mul]
      exact ih'

theorem leading_ne (zs : List ℤ) (hn : residue (top zs) % 23 ≠ 0) :
    π (integral zs).leadingCoeff ≠ 0 := by
  have h : (residue (top zs) : ZMod 23) ≠ 0 := by
    intro hz
    exact hn (by simpa using congrArg ZMod.val hz)
  rw [map_residue] at h
  rw [leading zs (by intro he; simp [he] at h)]
  exact h

theorem plus_spec (xs ys : List ℕ) :
    reduced (plus xs ys) = reduced xs + reduced ys := by
  induction xs generalizing ys with
  | nil => simp [plus,reduced]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,reduced]
    | cons y ys =>
      rw [plus, reduced, reduced, reduced, ih, Nat.cast_add, map_add]
      ring

theorem scale_spec (x : ℕ) (ys : List ℕ) :
    reduced (scale x ys) = C (x : ZMod 23) * reduced ys := by
  induction ys with
  | nil => simp [scale,reduced]
  | cons y ys ih =>
    rw [scale,reduced,reduced,ih,Nat.cast_mul,map_mul]
    ring

theorem times_spec (ys xs : List ℕ) :
    reduced (times ys xs) = reduced xs * reduced ys := by
  induction xs with
  | nil => simp [times,reduced]
  | cons x xs ih =>
    rw [times,plus_spec,scale_spec,reduced,reduced,ih,Nat.cast_zero,map_zero]
    ring

theorem clear_spec (xs : List ℕ) (h : clear xs = true) : reduced xs = 0 := by
  induction xs with
  | nil => exact rfl
  | cons x xs ih =>
    simp only [clear, Bool.and_eq_true,beq_iff_eq] at h
    rw [reduced, ih h.2, ← ZMod.natCast_mod x 23,h.1]
    simp

theorem checked_spec (xs : List ℕ) (h : (xs.headD 0) % 23 = 1 ∧ clear xs.tail = true) :
    reduced xs = 1 := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    change x % 23 = 1 ∧ clear xs = true at h
    rw [reduced, clear_spec xs h.2, ← ZMod.natCast_mod x 23,h.1]
    simp

end
end QSR.Pin
