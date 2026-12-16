import Defs0as
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Normal0as
open IsLocalRing
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {j : ℕ} {a b c d q : ResidueField O}

theorem iter_add (D : Derivation ℂ F F) (x y : F) (j : ℕ) :
    D^[j] (x+y) = D^[j] x + D^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem iter_neg (D : Derivation ℂ F F) (x : F) (j : ℕ) :
    D^[j] (-x) = -D^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,map_neg,Function.iterate_succ_apply']

theorem Bound.drop (px : Bound O D (j+1) x) : Bound O D j x :=
  fun k h => px k (Nat.lt_succ_of_lt h)

theorem Bound.diff (px : Bound O D (j+1) x) : Bound O D j (D x) := by
  intro k h
  exact px (k+1) (Nat.succ_lt_succ h)

theorem Bound.start (px : Bound O D (j+1) x) : x∈O :=
  px 0 j.succ_pos

theorem Bound.mul (px : Bound O D j x) (py : Bound O D j y) : Bound O D j (x*y) := by
  induction j generalizing x y with
  | zero => intro k h; omega
  | succ j ih =>
    intro k h
    cases k with
    | zero => exact O.mul_mem _ _ px.start py.start
    | succ k =>
      rw [Function.iterate_succ_apply, Derivation.leibniz,smul_eq_mul,smul_eq_mul,iter_add]
      exact O.add_mem _ _ (ih px.drop py.diff k (Nat.lt_of_succ_lt_succ h))
        (ih py.drop px.diff k (Nat.lt_of_succ_lt_succ h))

theorem mixed (px : Bound O D (j+1) x) (py : Bound O D (j+1) y) :
    D^[j+1] (x*y)-D^[j+1] x*y-x*D^[j+1] y ∈ O := by
  induction j generalizing x y with
  | zero =>
    change D (x*y)-D x*y-x*D y ∈ O
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    rw [show x*D y+y*D x-D x*y-x*D y=0 by ring]
    exact O.zero_mem
  | succ j ih =>
    have t := O.add_mem _ _ (ih px.drop py.diff) (ih py.drop px.diff)
    have e := O.add_mem _ _ (O.mul_mem _ _ (px (j+1) (by omega)) py.diff.start)
      (O.mul_mem _ _ (py (j+1) (by omega)) px.diff.start)
    rw [Function.iterate_succ_apply, Derivation.leibniz,smul_eq_mul,smul_eq_mul,iter_add,
      Function.iterate_succ_apply (n:=j+1),Function.iterate_succ_apply (n:=j+1)]
    convert O.add_mem _ _ t e using 1
    ring

theorem Regular.mul (px : Regular O D x) (py : Regular O D y) : Regular O D (x*y) := by
  intro j
  have h : Bound O D (j+1) x := fun n _ => px n
  exact h.mul (fun n _ => py n) j (by omega)

theorem Regular.diff (px : Regular O D x) : Regular O D (D x) :=
  fun j => px (j+1)

end QSR.Integration.Ord.AxisField.Lower.Normal0as
