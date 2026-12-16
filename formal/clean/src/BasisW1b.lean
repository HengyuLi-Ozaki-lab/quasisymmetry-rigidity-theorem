import BaseW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {ε : K} {e : O}

theorem basisW1b (co : ConstantsIn O) (dk : δ (j h)=0) (ik : k h ∈ O) (ij : j h ∈ O)
    {l : ℕ} (ll : 1 ≤ l)
    (jets : ∀ n : ℕ, 1 ≤ n → n ≤ l → ε^n * (e:K)^(n-1)*δ^[n] (k h) ∈ O) :
    Basis59 O ε e (symbol55 h r) l 0 := by
  have r0 (x : ℝ) : Band O ε e 0 0 0 (realInclusion x) := Band.scalar _ _ _ _ co (x:ℂ)
  have start {x : K} (a : x ∈ O) : Band O ε e 0 0 0 x := by
    intro n hn
    obtain rfl : n=0 := by omega
    simpa only [Nat.add_zero, pow_zero, one_mul, Function.iterate_zero_apply] using a
  have cj (n : ℕ) (lo : 1 ≤ n) (_hi : n ≤ l) : Band O ε e 0 n (n-1) (δ^[n] (j h)) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have z : δ^[i+1] (j h)=0 := by
      rw [Function.iterate_succ_apply,dk]
      clear lo _hi
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [z]
    exact Band.zero _ _ _ _ _ _
  have ck (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ l) : Band O ε e 0 n (n-1) (δ^[n] (k h)) := by
    intro u hu
    obtain rfl : u=0 := by omega
    exact jets n lo hi
  intro i hi ci
  interval_cases i
  · exact start ik
  · exact start ij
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


theorem lowW1b (co : ConstantsIn O) (dk : δ (j h)=0)
    {κ : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (se : Reduces O ε 0) {l n b : ℕ} (base : Basis59 O ε e (symbol55 h r) l 0)
    (lim : n < 99) (P p : Term55) (zero : read55 h r P = 0)
    (ok : check59 l n b (codeW1b (.sub P p)) = true) :
    Reduces O (ε^(n+1)*(e:K)^b*read55 h r p) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (κ*putConstant co (m.a:ℂ)) :=
    rk.mul (co.specialize (m.a:ℂ))
  have nz : κ*putConstant co (m.a:ℂ) ≠ 0 :=
    mul_ne_zero nk ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have t := (data_band co (as_member se) base u nz (code_specW1b h r dk _) ok lim).neg
  change Band O ε e 0 n b (-(read55 h r P-read55 h r p)) at t
  rw [zero,zero_sub,neg_neg] at t
  have q := se.mul (Reduces.self (⟨_,t.mem⟩:O))
  rw [zero_mul] at q
  rw [pow_succ',mul_assoc ε,mul_assoc ε]
  exact q

end QSR.Integration.Ord.AxisField.Lower
