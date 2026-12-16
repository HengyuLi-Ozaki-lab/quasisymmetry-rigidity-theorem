import Bounds84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

-- The base and digit bound are the ones in Pack.Mono55.
private theorem digit_add85 {p q x y : ℕ} (a : Good p x) (b : Good q y)
    (c : p + q < 65536) {i : ℕ} (hi : i < 36) :
    digit (x+y) i = digit x i + digit y i := by
  have small (j : ℕ) (hj : j < 36) : x / 65536^j % 65536 + y / 65536^j % 65536 < 65536 :=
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


private theorem times85 {m b : ℕ} (h : Good b m) {a : ℕ} (lt : a*b < 65536) :
    Good (a*b) (a*m) ∧ ∀ i, i<36 → digit (a*m) i = a*digit m i := by
  induction a with
  | zero =>
    simp [Good,digit]
  | succ a ih =>
    rw [Nat.succ_mul] at lt
    obtain ⟨p,q⟩ := ih (by omega)
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨good_add p h lt,fun i hi => ?_⟩
    rw [digit_add85 p h lt hi,q i hi,Nat.succ_mul]

private theorem radix85 (m i : ℕ) : digit (m*65536) (i+1) = digit m i := by
  unfold digit
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by decide : 0 < 65536)]

private theorem shift85 {m b : ℕ} (h : Good b m) : Good b (m*65536) := by
  rintro (_|i) hi
  · simp [digit]
  rw [radix85]
  exact h i (by omega)

/-- The earliest weight is the most significant digit. -/
noncomputable def mask85 (w : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i acc => acc * 65536 + w i)

noncomputable def dot85 (w : ℕ → ℕ) (m : ℕ) : ℕ := digit (mask85 w 36 * m) 35

theorem dot_eq85 {w : ℕ → ℕ} {m b : ℕ}
    (h : Good b m) (lim : 36*6*b < 65536) (cap : ∀ i, i<36 → w i ≤ 6) :
    dot85 w m = cost63 w m 36 := by
  have aux (n : ℕ) (le : n ≤ 36) :
      Good (n*6*b) (mask85 w n * m) ∧
      (n ≠ 0 → digit (mask85 w n * m) (n-1) = cost63 w m n) := by
    induction n with
    | zero => simp [mask85,Good,digit]
    | succ n ih =>
      obtain ⟨p,q⟩ := ih (by omega)
      have large : n*6*b+6*b < 65536 := by
        rw [← Nat.add_mul,← Nat.succ_mul]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)) lim
      have cw := Nat.mul_le_mul_right b (cap n le)
      obtain ⟨hm,dm⟩ := times85 h (lt_of_le_of_lt cw (by omega))
      have shape : mask85 w (n+1) * m = mask85 w n * m * 65536 + w n * m := by
        change (mask85 w n * 65536 + w n)*m = _
        ring
      rw [shape]
      have ok := shift85 p
      refine ⟨(good_add ok hm (by omega)).mono ?_, fun _ => ?_⟩
      · rw [Nat.succ_mul,Nat.add_mul]
        exact Nat.add_le_add_left cw _
      rw [Nat.add_sub_cancel,digit_add85 ok hm (by omega) le,dm n le]
      change _ = cost63 w m n + w n * digit m n
      congr 1
      cases n with
      | zero => simp [mask85,cost63,digit]
      | succ n => rw [radix85]; exact q (by omega)
  exact (aux 36 le_rfl).2 (by decide)

end QSR.Integration.Ord.AxisField.Lower
