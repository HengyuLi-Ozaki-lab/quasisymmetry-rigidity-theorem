import Setup2v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f


namespace PackT.Scale2s
variable {ρ τ : ℕ → K} {n : ℕ}

noncomputable def Agrees2v (ρ τ : ℕ → K) : Prop :=
  ∀ j, (j=0 ∨ 2 ≤ j ∧ j ≤ 16 ∨ 41 ≤ j ∧ j ≤ 45 ∨ 52 ≤ j ∧ j ≤ 55) → ρ j = τ j

theorem digit_range2v {a d i : ℕ} (m : n / 65536^a % 65536^d = 0)
    (lo : a ≤ i) (hi : i < a+d) : digit n i = 0 := by
  have dv := dvd_trans (pow_dvd_pow (65536:ℕ) (show i-a+1 ≤ d by omega))
    (Nat.dvd_of_mod_eq_zero m)
  obtain ⟨k,eq⟩ := dv
  unfold digit
  conv => lhs; arg 1; arg 2; arg 2; rw [show i = a+(i-a) by omega]
  rw [pow_add,←Nat.div_div_eq_div_mul,eq,pow_succ, mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 65536)),Nat.mul_mod_right]

theorem value_agree2v (h : Agrees2v ρ τ) (ok : shape n = true) : value ρ n = value τ n := by
  unfold shape at ok
  obtain ⟨one,mid,mid',top⟩ := of_decide_eq_true ok
  unfold value
  apply Finset.prod_congr rfl
  intro i _
  by_cases use : i=0 ∨ 2 ≤ i ∧ i ≤ 16 ∨ 41 ≤ i ∧ i ≤ 45 ∨ 52 ≤ i ∧ i ≤ 55
  · rw [h i use]
  have zero : digit n i = 0 := by
    rcases (show i=1 ∨ (17 ≤ i ∧ i < 17+24) ∨ (46 ≤ i ∧ i < 46+6) ∨ 56 ≤ i by omega) with
      rfl | ⟨a,b⟩ | ⟨a,b⟩ | a
    · exact one
    · exact digit_range2v mid a b
    · exact digit_range2v mid' a b
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
      unfold digit
      rw [pow_add,←Nat.div_div_eq_div_mul,top,Nat.zero_div,Nat.zero_mod]
  rw [zero,pow_zero,pow_zero]

theorem sum_agree2v (h : Agrees2v ρ τ) (e t a : K) (m : ℕ) (p : Data)
    (ok : accepted m p = true) : sum ρ e t a m p.d p.p = sum τ e t a m p.d p.p := by
  have key (b : ℕ) (r : Raw) (s : support r = true) :
      sum ρ e t a m b r = sum τ e t a m b r := by
    induction r with
    | nil => rfl
    | node n c r ih =>
      change (shape n && support r) = true at s
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp s
      change (c:K)*block ρ e t a m b n + sum ρ e t a m b r =
        (c:K)*block τ e t a m b n + sum τ e t a m b r
      unfold block
      rw [ih v,value_agree2v h u]
  exact key p.d p.p (Bool.and_eq_true_iff.mp ok).2

end PackT.Scale2s

end QSR.Integration.Ord.AxisField.Lower
