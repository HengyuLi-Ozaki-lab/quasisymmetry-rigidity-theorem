import Assembly62
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))

def KnownSeven : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 7 → seed58 h c i (k h) ∈ O ∧ seed58 h c i (j h) ∈ O

variable {h} {c : FastChart O (fastU h) (fastV h)}
theorem jet_seven {x : K} (v : ∀ i, 1 ≤ i → i ≤ 7 → seed58 h c i x ∈ O)
    (n l : ℕ) (pos : 1 ≤ n) (le : n+l ≤ 7) :
    Band O ((δ (k h))⁻¹) c.e l n (n-1) (δ^[n] x) := by
  intro i hi
  have t := v (n+i) (by omega) (by omega)
  unfold seed58 at t
  rw [show n+i-1 = n-1+i by omega,add_comm n i,Function.iterate_add_apply,add_comm i n] at t
  exact t

theorem base_seven {x : K} (a : x ∈ O) (v : ∀ i, 1 ≤ i → i ≤ 7 → seed58 h c i x ∈ O)
    (l : ℕ) (le : l ≤ 7) : Band O ((δ (k h))⁻¹) c.e l 0 0 x := by
  intro i hi
  by_cases zero : i = 0
  · subst i
    simpa only [Nat.add_zero,pow_zero,one_mul,Function.iterate_zero_apply] using a
  have t := v i (by omega) (by omega)
  have m' := O.toSubring.mul_mem c.e.property t
  convert m' using 1
  unfold seed58
  rw [Nat.zero_add,show (c.e:K)^i = (c.e:K)^(i-1)*(c.e:K) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]]
  ring

variable (h) (c : FastChart O (fastU h) (fastV h))
include p in
theorem basis_seven (z : KnownSeven h c) {l q : ℕ} (ll : 1 ≤ l) (le : l+q ≤ 7) :
    Basis59 O ((δ (k h))⁻¹) c.e (symbol55 h r) l q := by
  have vk := fun i a b => (z i a b).1
  have vj := fun i a b => (z i a b).2
  have r0 (x : ℝ) : Band O ((δ (k h))⁻¹) c.e q 0 0 (realInclusion x) :=
    Band.scalar _ _ _ _ p.base (x:ℂ)
  have ck (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ l) := jet_seven vk n q lo (by omega)
  have cj (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ l) := jet_seven vj n q lo (by omega)
  intro i hi ci
  interval_cases i
  · exact base_seven (as_member p.curv) vk q (by omega)
  · exact base_seven (as_member p.shear) vj q (by omega)
  · exact r0 m.a
  · exact r0 m.b
  · exact r0 m.lam
  · exact r0 r.K₀
  · exact r0 (r.p₂ 0)
  · exact r0 (r.p₂ 1)
  · exact r0 (r.p₂ 2)
  · exact r0 (r.m₂ 0)
  · exact r0 (r.m₂ 1)
  · exact r0 (r.m₂ 2)
  · exact r0 (r.f₃ 0)
  · exact r0 (r.f₃ 1)
  · exact r0 (r.f₃ 2)
  · exact r0 (r.f₃ 3)
  · exact r0 r.n₂
  · have he : 1 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 17 = 1 := by simp [degree59,order56,he]
    have b : level56 l 17 = 0 := by simp [level56,order56,he]
    rw [a,b]
    exact ck 1 (by decide) he
  · have he : 2 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 18 = 2 := by simp [degree59,order56,he]
    have b : level56 l 18 = 1 := by simp [level56,order56,he]
    rw [a,b]
    exact ck 2 (by decide) he
  · have he : 3 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 19 = 3 := by simp [degree59,order56,he]
    have b : level56 l 19 = 2 := by simp [level56,order56,he]
    rw [a,b]
    exact ck 3 (by decide) he
  · have he : 4 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 20 = 4 := by simp [degree59,order56,he]
    have b : level56 l 20 = 3 := by simp [level56,order56,he]
    rw [a,b]
    exact ck 4 (by decide) he
  · have he : 5 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 21 = 5 := by simp [degree59,order56,he]
    have b : level56 l 21 = 4 := by simp [level56,order56,he]
    rw [a,b]
    exact ck 5 (by decide) he
  · have he : 6 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 22 = 6 := by simp [degree59,order56,he]
    have b : level56 l 22 = 5 := by simp [level56,order56,he]
    rw [a,b]
    exact ck 6 (by decide) he
  · have he : 1 ≤ l := by
      simp [degree59,order56] at ci
      exact ll
    have a : degree59 l 23 = 1 := by simp [degree59,order56,he]
    have b : level56 l 23 = 0 := by simp [level56,order56,he]
    rw [a,b]
    exact cj 1 (by decide) he
  · have he : 2 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 24 = 2 := by simp [degree59,order56,he]
    have b : level56 l 24 = 1 := by simp [level56,order56,he]
    rw [a,b]
    exact cj 2 (by decide) he
  · have he : 3 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 25 = 3 := by simp [degree59,order56,he]
    have b : level56 l 25 = 2 := by simp [level56,order56,he]
    rw [a,b]
    exact cj 3 (by decide) he
  · have he : 4 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 26 = 4 := by simp [degree59,order56,he]
    have b : level56 l 26 = 3 := by simp [level56,order56,he]
    rw [a,b]
    exact cj 4 (by decide) he
  · have he : 5 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 27 = 5 := by simp [degree59,order56,he]
    have b : level56 l 27 = 4 := by simp [level56,order56,he]
    rw [a,b]
    exact cj 5 (by decide) he
  · have he : 6 ≤ l := by
      simp [degree59,order56] at ci
      first | exact ci | split at ci <;> omega
    have a : degree59 l 28 = 6 := by simp [degree59,order56,he]
    have b : level56 l 28 = 5 := by simp [level56,order56,he]
    rw [a,b]
    exact cj 6 (by decide) he
  · exact r0 r.C₂
  · exact r0 (r.m₃ 0)
  · exact r0 (r.m₃ 1)
  · exact r0 (r.m₃ 2)
  · exact r0 (r.m₃ 3)
  · exact False.elim ((by decide : ¬99 < 99) ci)
  · exact False.elim ((by decide : ¬99 < 99) ci)

end QSR.Integration.Ord.AxisField.Fast
