import Mathlib.Data.Int.Basic
namespace QSR.PinCert

abbrev P := List (List (List ℤ))

def hr (h : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::as => a+h*hr h as

def xr (h x : ℤ) : List (List ℤ) → ℤ
  | [] => 0
  | a::as => hr h a + x*xr h x as

def yr (h x y : ℤ) : P → ℤ
  | [] => 0
  | a::as => xr h x a + y * yr h x y as

def pack (n W V : ℕ) (p : P) := yr (Int.ofNat (2^n)) (Int.ofNat (2^(n*W))) (Int.ofNat (2^(n*W*V))) p

end QSR.PinCert
