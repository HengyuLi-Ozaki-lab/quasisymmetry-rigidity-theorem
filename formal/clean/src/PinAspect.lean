import Pin
import PinRaw
import Mathlib.Tactic.Linarith

/-! Undo the stripping of the three linear factors, checking the original
primitive coefficient lists themselves in the kernel. -/
namespace QSR.Pin
open Polynomial
noncomputable section

def linear (r : ℤ) : List ℤ → ℤ → List ℤ
  | [], b => [b]
  | a :: as, b => (b - r*a) :: linear r as a

def repeated (r : ℤ) : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | n+1, xs => linear r (repeated r n xs) 0

def inflate (a b c : ℕ) (xs : List ℤ) :=
  repeated 0 a (repeated 1 b (repeated 2 c xs))

theorem linear_spec (r : ℤ) (xs : List ℤ) (b : ℤ) :
    integral (linear r xs b) = C b + (X - C r) * integral xs := by
  induction xs generalizing b with
  | nil => simp [linear,integral]
  | cons a as ih =>
    rw [linear,integral,integral,ih,map_sub,map_mul]
    ring

theorem repeated_spec (r : ℤ) (n : ℕ) (xs : List ℤ) :
    integral (repeated r n xs) = (X-C r)^n * integral xs := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    rw [repeated,linear_spec,ih,map_zero,zero_add,pow_succ]
    ring

theorem strip {x : ℝ} (lo : 0 < x) (hi : x < 1)
    {a b c : ℕ} {xs : List ℤ} (h : aeval x (integral (inflate a b c xs)) = 0) :
    aeval x (integral xs) = 0 := by
  have h₁ : x - 1 ≠ 0 := by linarith
  have h₂ : x - 2 ≠ 0 := by linarith
  simp only [inflate,repeated_spec,map_zero,map_one,map_ofNat,map_sub,sub_zero,
    map_mul,map_pow,aeval_X] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (pow_ne_zero a lo.ne'))).resolve_left (pow_ne_zero b h₁))).resolve_left (pow_ne_zero c h₂)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem raw_first : rawFirst = inflate 47 13 2 first := by rfl

theorem raw_second : rawSecond = inflate 61 18 1 second := by rfl

theorem no_aspect {x : ℝ} (lo : 0 < x) (hi : x < 1)
    (h₁ : aeval x (integral rawFirst) = 0)
    (h₂ : aeval x (integral rawSecond) = 0) : False :=
  no_common x (strip lo hi (a:=47) (b:=13) (c:=2) (raw_first ▸ h₁))
    (strip lo hi (a:=61) (b:=18) (c:=1) (raw_second ▸ h₂))

end
end QSR.Pin
