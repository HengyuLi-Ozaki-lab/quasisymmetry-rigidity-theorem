import PinData
namespace QSR.Pin

def plus : List ℕ → List ℕ → List ℕ
  | [], y => y
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x + y)::plus xs ys

def scale (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => a*x :: scale a xs

def times (ys : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => plus (scale x ys) (0 :: times ys xs)

def clear : List ℕ → Bool
  | [] => true
  | x::xs => x % 23 == 0 && clear xs

def witness : List ℕ :=
  plus (times redFirst bezFirst) (times redSecond bezSecond)

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem checked : (witness.headD 0) % 23 = 1 ∧ clear witness.tail = true := by
  decide +kernel
end QSR.Pin
