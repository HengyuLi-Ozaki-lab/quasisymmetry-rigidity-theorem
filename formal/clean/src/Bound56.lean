import Weights56
import Eval55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

theorem cost_sum (w : ℕ → ℕ) (m n : ℕ) :
    cost56 w m n = ∑ i ∈ Finset.range n, w i * digit m i := by
  induction n with
  | zero => simp [cost56]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

variable {F : Type} [Field F] {O : ValuationSubring F}
  {ε : F} {e ω : O} {σ : ℕ → F} {l n b t : ℕ}

def Sized56 (O : ValuationSubring F) (ε : F) (e ω : O) (σ : ℕ → F) (l n : ℕ) : Prop :=
  ∀ i : ℕ, i < 36 → order56 l i ≤ n →
    ε ^ order56 l i * (e:F) ^ level56 l i * (ω:F) ^ extra56 l i * σ i ∈ O

theorem increase56 {x y : F} {a b : ℕ} (hx : x ∈ O) (le : a ≤ b)
    (h : x^a * y ∈ O) : x^b * y ∈ O := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm,pow_add,mul_assoc]
  exact O.toSubring.mul_mem (O.pow_mem hx c) h

theorem bound_monomial (he : ε ∈ O) (seed : Sized56 O ε e ω σ l n)
    {m : ℕ} (ok : fits56 l n b t m = true) :
    ε^n * (e:F)^b * (ω:F)^t * Pack.value σ m ∈ O := by
  simp only [fits56,Bool.and_eq_true_iff,Nat.ble_eq,cost_sum] at ok
  obtain ⟨⟨hn,hb⟩,ht⟩ := ok
  have product : ∏ i ∈ Finset.range 36,
      (ε ^ order56 l i * (e:F) ^ level56 l i * (ω:F) ^ extra56 l i * σ i)^digit m i ∈ O := by
    apply O.prod_mem
    intro i hi
    by_cases hz : digit m i = 0
    · rw [hz,pow_zero]; exact O.one_mem
    have le : order56 l i * digit m i ≤ n :=
      (Finset.single_le_sum (f := fun j => order56 l j * digit m j)
        (fun _ _ => Nat.zero_le _) hi).trans hn
    exact O.pow_mem (seed i (Finset.mem_range.mp hi)
      ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans le)) _
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at product
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
  rw [hf,hg,hj,pow_add,pow_add,pow_add]
  have q := O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem he f) (O.pow_mem e.property g))
    (O.pow_mem ω.property j)
  unfold Pack.value
  convert O.toSubring.mul_mem q product using 1
  ring


end QSR.Integration.Ord.AxisField.Fast
