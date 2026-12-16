import Codes65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {O : ValuationSubring F}
  {ε t : F} {σ ρ : ℕ → F} {n : ℕ}

structure Env65 (O : ValuationSubring F) (t ε : F) (σ ρ : ℕ → F) : Prop where
  nt : t ≠ 0
  st : Reduces O t 0
  he : Reduces O ε 0
  series : Taylor65 O t ε 0 (Form65.eval ρ epsForm65)
  slots : ∀ i : ℕ, i < 36 →
    Taylor65 O t (ε^order63 6 i * σ i) (Form65.eval ρ (pointForm65 i))
      (Form65.eval ρ (speedForm65 i))

namespace Env65
variable (v : Env65 O t ε σ ρ)
include v

theorem eps : Tracks65 O t ρ ε Dual65.epsilon := by
  have z : Correct ρ 0 (zlit65 0) := by simpa using zlit65_spec ρ 0
  exact ⟨_,_,v.series,z,Form65.code_spec _ _⟩

theorem prod (m : ℕ) (a : ℕ) (le : a ≤ 36) :
    Tracks65 O t ρ (∏ i ∈ Finset.range a, (ε^order63 6 i * σ i)^digit m i) (product65 m a) := by
  induction a with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty]
    simpa only [Int.cast_one] using Tracks65.integer O t ρ 1
  | succ a ih =>
    rw [Finset.prod_range_succ]
    change Tracks65 _ _ _ _ (if digit m a == 0 then product65 m a else
      (product65 m a).mul ((Dual65.slot a).power (digit m a)))
    split
    · next hz =>
      rw [eq_of_beq hz,pow_zero,mul_one]
      exact ih (by omega)
    · have q : Tracks65 O t ρ (ε^order63 6 a * σ a) (Dual65.slot a) :=
        ⟨_,_,v.slots _ le,Form65.code_spec _ _,Form65.code_spec _ _⟩
      exact (ih (by omega)).mul (q.pow v.st _) v.st

theorem monomial (m : ℕ) :
    Tracks65 O t ρ (ε^weight65 m * Pack.value σ m) (product65 m 36) := by
  have q := v.prod m 36 le_rfl
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at q
  unfold weight65 Pack.value
  rw [cost_sumx]
  exact q

theorem negligible {m : ℕ} (z : ℤ) (lo : weight65 m + 2 ≤ n) :
    Taylor65 O t (ε^n * ((z:F)*Pack.value σ m)) 0 0 := by
  have ratio : ε/t ∈ O := by
    obtain ⟨u,hu,eq,_⟩ := v.series.term
    rw [eq,zero_add,mul_div_cancel_left₀ _ v.nt]
    exact hu
  obtain ⟨c,d,hy,_⟩ := v.monomial m
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le lo
  have u := O.toSubring.mul_mem (O.pow_mem (as_member v.he) i)
    (O.toSubring.mul_mem (Taylor65.int O t z).base (hy.mem v.st))
  have tr := Taylor65.low v.st v.he ratio v.nt u
  rw [eq,pow_add,pow_add]
  convert tr using 1
  ring

theorem track {p : Raw} (ok : fits65 n p = true) :
    Tracks65 O t ρ (ε^n * p.meaning σ) (trace65 n p) := by
  induction p with
  | nil =>
    change Tracks65 _ _ _ (_ * (0:F)) _
    rw [mul_zero]
    simpa only [Int.cast_zero] using Tracks65.integer O t ρ 0
  | node m z p ih =>
    obtain ⟨le,hp⟩ := Bool.and_eq_true_iff.mp ok
    have lea : weight65 m ≤ n := Nat.ble_eq.mp le
    rw [Raw.mn,mul_add]
    change Tracks65 _ _ _ _ (if Nat.ble (weight65 m+2) n then trace65 n p
      else ((Dual65.integer z).mul (part65 n m)).plus (trace65 n p))
    split
    · next hz =>
      obtain ⟨c,d,q,hc,hd⟩ := ih hp
      have u := (v.negligible (m:=m) z (Nat.ble_eq.mp hz)).add q
      rw [zero_add,zero_add] at u
      exact ⟨_,_,u,hc,hd⟩
    · next hz =>
      have pr := (v.eps.pow v.st (n-weight65 m)).mul (v.monomial m) v.st
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel lea] at pr
      have tr := (Tracks65.integer O t ρ z).mul pr v.st
      rw [mul_left_comm] at tr
      simp only [part65,if_neg hz]
      exact tr.add (ih hp)

end Env65

end QSR.Integration.Ord.AxisField.Fast
