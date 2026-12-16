import Jet0av
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Taylor0av
open IsLocalRing Fast Normal0as
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {a b c : ℕ→ResidueField O}

theorem pick (co : ConstantsIn O) (h : Regular O D x) : ∃ a, Jet O D x a := by
  letI : CharZero (ResidueField O) := co.characteristic
  refine ⟨fun n => residue O ⟨_,h n⟩/(n.factorial:ResidueField O),?_⟩
  intro n
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_pos.ne')]
  exact Reduces.self (⟨_,h n⟩:O)

theorem Jet.unique (h : Jet O D x a) (k : Jet O D x b)
    (co : ConstantsIn O) : a=b := by
  letI : CharZero (ResidueField O) := co.characteristic
  funext n
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_pos.ne') ((h n).unique (k n))

theorem Jet.add (h : Jet O D x a) (k : Jet O D y b) : Jet O D (x+y) (a+b) := by
  intro n
  rw [iter_add,Pi.add_apply,mul_add]
  exact (h n).add (k n)

theorem Jet.neg (h : Jet O D x a) : Jet O D (-x) (-a) := by
  intro n
  rw [iter_neg,Pi.neg_apply,mul_neg]
  exact (h n).neg

theorem Jet.sub (h : Jet O D x a) (k : Jet O D y b) : Jet O D (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem constant (co : ConstantsIn O) (v : ℂ) :
    Jet O D (algebraMap ℂ F v) (sc (putConstant co v)) := by
  intro n
  cases n with
  | zero =>
    simpa only [Function.iterate_zero_apply,Nat.factorial_zero,Nat.cast_one,one_mul,sc,if_true]
      using co.specialize v
  | succ n =>
    rw [Function.iterate_succ_apply,Derivation.map_algebraMap,iter_zero,sc,if_neg (by omega),
      mul_zero]
    exact Reduces.zero O

theorem natural (co : ConstantsIn O) (n : ℕ) : Jet O D (n:F) (sc n) := by
  simpa only [map_natCast] using constant (D:=D) co n

theorem one (co : ConstantsIn O) : Jet O D 1 (sc 1) := by
  simpa only [map_one] using constant (D:=D) co 1

theorem zero (co : ConstantsIn O) : Jet O D 0 0 := by
  intro n
  rw [iter_zero,Pi.zero_apply,mul_zero]
  exact Reduces.zero O

theorem Jet.pow (h : Jet O D x a) (co : ConstantsIn O) (n : ℕ) :
    Jet O D (x^n) (power a n) := by
  induction n with
  | zero => rw [pow_zero];exact one co
  | succ n ih => rw [pow_succ];exact ih.mul h

theorem Jet.null (h : Jet O D x a) (co : ConstantsIn O) (e : x=0) : a=0 := by
  subst x
  exact h.unique (zero co) co

noncomputable def shift {E : Type} [_root_.Field E] : ℕ→E :=
  fun n => if n=1 then 1 else 0

theorem time (p : Clock I O s D) : Jet O D s shift := by
  intro n
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply,shift,if_neg (by decide),mul_zero]
    exact p.ts
  | succ n =>
    rw [Function.iterate_succ_apply,p.ds]
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply,shift,if_pos rfl,Nat.factorial_one,Nat.cast_one,mul_one]
      exact Reduces.one O
    | succ n =>
      rw [Function.iterate_succ_apply,show D 1=0 by simpa only [map_one] using D.map_algebraMap (1:ℂ),
        iter_zero,shift,if_neg (by omega),mul_zero]
      exact Reduces.zero O

end QSR.Integration.Ord.AxisField.Lower.Taylor0av
