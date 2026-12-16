import Final0as
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Taylor0av
open IsLocalRing Fast Normal0as
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {a b c : ℕ→ResidueField O}

open Finset

def Jet (O : ValuationSubring F) (D : Derivation ℂ F F) (x : F)
    (a : ℕ→ResidueField O) : Prop :=
  ∀ n : ℕ, Reduces O (D^[n] x) ((n.factorial:ResidueField O)*a n)

section Ring
variable {E : Type} [_root_.Field E]

noncomputable def sc (x : E) : ℕ→E := fun n => if n=0 then x else 0
noncomputable def diff (a : ℕ→E) : ℕ→E := fun n => (n+1)*a (n+1)
noncomputable def eul (a : ℕ→E) : ℕ→E := fun n => n*a n
noncomputable def prod (a b : ℕ→E) (n : ℕ) : E :=
  ∑ i ∈ range (n+1), a i * b (n-i)
noncomputable def power (a : ℕ→E) : ℕ → ℕ → E :=
  @Nat.rec (fun _ => ℕ→E) (sc 1) (fun _ r => prod r a)

theorem leib (a b : ℕ→E) (n : ℕ) :
    prod a (diff b) n + prod (diff a) b n = (↑(n+1):E)*prod a b (n+1) := by
  have e1 : prod a (diff b) n =
      ∑ i ∈ range (n+1+1), (↑(n+1-i):E) * (a i*b (n+1-i)) := by
    rw [sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    unfold prod
    apply sum_congr rfl
    intro i hi
    have u := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,Nat.cast_add,Nat.cast_one,diff]
    ring
  have e2 : prod (diff a) b n =
      ∑ i ∈ range (n+1+1), (i:E) * (a i*b (n+1-i)) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.add_sub_add_right]
    unfold prod
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_add,Nat.cast_one,diff]
    ring
  rw [e1,e2,← sum_add_distrib,prod,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← add_mul,← Nat.cast_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]

end Ring

theorem Jet.regular (h : Jet O D x a) : Regular O D x := fun n => as_member (h n)

theorem Jet.head (h : Jet O D x a) : Reduces O x (a 0) := by
  simpa only [Function.iterate_zero_apply,Nat.factorial_zero,Nat.cast_one,one_mul] using h 0

theorem Jet.diff (h : Jet O D x a) : Jet O D (D x) (diff a) := by
  intro n
  have u := h (n+1)
  rw [Function.iterate_succ_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at u
  convert u using 1
  rw [Taylor0av.diff]
  ring

theorem Jet.mul (h : Jet O D x a) (k : Jet O D y b) : Jet O D (x*y) (prod a b) := by
  intro n
  induction n generalizing x y a b with
  | zero =>
    rw [Function.iterate_zero_apply,Nat.factorial_zero,Nat.cast_one,one_mul]
    simpa only [prod,Nat.zero_add,Finset.sum_range_one,Nat.sub_self] using h.head.mul k.head
  | succ n ih =>
    rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      mul_comm y (D x),iter_add,Nat.factorial_succ,Nat.cast_mul]
    have u := (ih h k.diff).add (ih h.diff k)
    rw [← mul_add,leib] at u
    convert u using 1
    ring

theorem Jet.euler (h : Jet O D x a) (p : Clock I O s D) (mx : x∈I) : Jet O D (s*D x) (eul a) := by
  intro n
  have low := p.still _ (p.iter mx n) (h.regular n)
  have cn : Reduces O (n:F) (n:ResidueField O) := by
    simpa only [map_natCast] using p.co.specialize (n:ℂ)
  rw [p.euler_iter]
  convert low.add (cn.mul (h n)) using 1
  rw [eul]
  ring

end QSR.Integration.Ord.AxisField.Lower.Taylor0av
