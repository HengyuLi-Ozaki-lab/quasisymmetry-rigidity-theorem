import Common2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

/-- A bitwise test for the digit-wise bound. On success b need not be a power
of two. For power-of-two b the comparison admits every allowed digit. -/
noncomputable def valid2f (n b : ℕ) : Bool :=
  decide (0 < b ∧ b ≤ 16777216) &&
  ((n &&& ((b-1)*((16777216^304-1)/(16777216-1)))) == n)

private noncomputable def ones2f (m : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun _ s => 1 + 16777216*s) m

private theorem ones_eq2f (m : ℕ) : 1+16777215*ones2f m = 16777216^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 1+16777215*(1+16777216*ones2f m) = _
    rw [pow_succ,← ih]
    ring

private theorem ones_sum2f (m : ℕ) : (16777216^m-1)/(16777216-1) = ones2f m := by
  rw [← ones_eq2f, Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left _ (show 0 < 16777215 from by decide)

private theorem ones_bound2f {d : ℕ} (hd : d < 16777216) (m j : ℕ) :
    dig2f (d*ones2f m) j ≤ d := by
  induction m generalizing j with
  | zero =>
    change dig2f (d*0) j ≤ _
    simp [dig2f]
  | succ m ih =>
    change dig2f (d*(1+16777216*ones2f m)) j ≤ _
    rw [show d*(1+16777216*ones2f m) = d+16777216*(d*ones2f m) by ring]
    unfold dig2f
    cases j with
    | zero =>
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    | succ j =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 16777216),Nat.div_eq_of_lt hd,zero_add]
      exact ih j

private theorem and_dig2f (n m j : ℕ) :
    dig2f (n &&& m) j = dig2f n j &&& dig2f m j := by
  unfold dig2f
  rw [show (16777216:ℕ)=2^24 by decide,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem mask2f (n b : ℕ) (h : valid2f n b = true) (j : ℕ) : dig2f n j < b := by
  unfold valid2f at h
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,ones_sum2f] at h
  obtain ⟨⟨hp,hb⟩,eq⟩ := h
  have hd : b-1 < 16777216 := by omega
  have le : dig2f n j ≤ b-1 := by
    calc
      dig2f n j = (dig2f n j &&& dig2f ((b-1)*ones2f 304) j) := by
        rw [← and_dig2f,eq]
      _ ≤ dig2f ((b-1)*ones2f 304) j := Nat.and_le_right
      _ ≤ b-1 := ones_bound2f hd _ _
  omega

end QSR.Integration.Ord.AxisField.Lower
