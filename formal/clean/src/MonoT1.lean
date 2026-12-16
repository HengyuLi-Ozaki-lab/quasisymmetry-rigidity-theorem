import JointCases156

/-! A Kronecker code for exponents in the 62 slots of symbolW0q.
The multiplication law is restricted by an explicit bound on carries. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
variable {F : Type} [Field F]

noncomputable def digit (n i : ℕ) : ℕ := n / 65536^i % 65536

def Good (b n : ℕ) : Prop := ∀ i : ℕ, i < 62 → digit n i ≤ b

noncomputable def value (σ : ℕ → F) (n : ℕ) : F :=
  ∏ i ∈ Finset.range 62, σ i ^ digit n i

theorem Good.mono {a b x : ℕ} (h : Good a x) (le : a ≤ b) : Good b x :=
  fun i hi => (h i hi).trans le

private theorem digit_add {p q x y : ℕ} (a : Good p x) (b : Good q y)
    (c : p + q < 65536) {i : ℕ} (hi : i < 62) :
    digit (x+y) i = digit x i + digit y i := by
  have small (j : ℕ) (hj : j < 62) : x / 65536^j % 65536 + y / 65536^j % 65536 < 65536 :=
    lt_of_le_of_lt (Nat.add_le_add (a j hj) (b j hj)) c
  have quot : (x+y) / 65536^i = x / 65536^i + y / 65536^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Nat.lt_of_succ_lt hi
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih h, Nat.add_div (by decide : 0 < 65536),
        if_neg (not_le.mpr (small i h)), add_zero, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold digit
  rw [quot, Nat.add_mod, Nat.mod_eq_of_lt (small i hi)]

theorem good_add {p q x y : ℕ} (a : Good p x) (b : Good q y)
    (c : p + q < 65536) : Good (p+q) (x+y) := by
  intro i hi
  rw [digit_add a b c hi]
  exact Nat.add_le_add (a i hi) (b i hi)

theorem value_add (σ : ℕ → F) {p q x y : ℕ} (a : Good p x) (b : Good q y)
    (c : p + q < 65536) : value σ (x+y) = value σ x * value σ y := by
  unfold value
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [digit_add a b c (Finset.mem_range.mp hi), pow_add]

theorem good_zero : Good 0 0 := by
  intro i _
  simp [digit]

theorem value_zero (σ : ℕ → F) : value σ 0 = 1 := by
  simp [value, digit]

private theorem digit_atom (i j : ℕ) : digit (65536^i) j = if j = i then 1 else 0 := by
  unfold digit
  rcases lt_trichotomy j i with h|h|h
  · rw [if_neg h.ne]
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ i from h)
    rw [eq, pow_add, pow_succ, mul_assoc, Nat.mul_div_cancel_left _
      (Nat.pow_pos (by decide : 0 < 65536)), Nat.mul_mod_right]
  · rw [h, if_pos rfl, Nat.div_self (Nat.pow_pos (by decide : 0 < 65536))]
  · rw [if_neg h.ne', Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 65536) h),
      Nat.zero_mod]

theorem good_atom (i : ℕ) (_hi : i < 62) : Good 1 (65536^i) := by
  intro j hj
  rw [digit_atom]
  split <;> omega

theorem value_atom (σ : ℕ → F) (i : ℕ) (hi : i < 62) : value σ (65536^i) = σ i := by
  unfold value
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp [digit_atom]
  · intro j _ ne
    rw [digit_atom, if_neg ne, pow_zero]

end QSR.Integration.Ord.AxisField.Lower.PackT
