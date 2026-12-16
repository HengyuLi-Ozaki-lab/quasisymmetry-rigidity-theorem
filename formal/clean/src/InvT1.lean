import DataT1

/-! Reciprocal of a positive multiple of a monomial in k and a. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [CharZero F] {σ : ℕ → F} {x : F} {a : Data}

private theorem scaled_code_cap (n q : ℕ) (hq : Good 1 q) (hn : n < 65536) :
    Good n (n*q) := by
  induction n with
  | zero => rw [zero_mul]; exact good_zero
  | succ n ih =>
    rw [Nat.succ_mul]
    exact good_add (ih (by omega)) hq hn

private theorem complement (m n i t d : ℕ) (em : m ≤ t) (en : n ≤ t)
    (hi : i = m+n*65536^2) (small : 2*(d+t) < 65536) :
    Good (2*(d+t)) ((d+t-m)+(d+t-n)*65536^2) ∧
    i + ((d+t-m)+(d+t-n)*65536^2) = (d+t)*unitCode := by
  have a := scaled_code_cap (d+t-m) (65536^0) (good_atom 0 (by decide)) (by omega)
  have b := scaled_code_cap (d+t-n) (65536^2) (good_atom 2 (by decide)) (by omega)
  rw [pow_zero,mul_one] at a
  refine ⟨(good_add a b (by omega)).mono (by omega),?_⟩
  rw [hi,add_add_add_comm,← Nat.add_mul,Nat.add_sub_of_le (show m ≤ d+t from by omega),
    Nat.add_sub_of_le (show n ≤ d+t from by omega)]
  unfold unitCode
  rw [Nat.mul_add,Nat.mul_one]

noncomputable def signedUnit (a : Data) (i : ℕ) (u : ℤ) : Data :=
  let m := i % 65536
  let n := i / (65536^2)
  let t := max m n
  let b := 2*(a.d+t)
  ⟨a.ok && decide (0 < u) && (i == m+n*65536^2) && decide (a.b+b < 65536),
    b,t,u.toNat,.node ((a.d+t-m)+(a.d+t-n)*65536^2) (a.s:ℤ) .nil⟩

noncomputable def Data.inverse (a : Data) : Data :=
  let bad : Data := ⟨false,0,0,0,.nil⟩
  @Raw.rec (fun _ => Data) bad (fun i u q _ =>
    @Raw.rec (fun _ => Data) (signedUnit a i u) (fun _ _ _ _ => bad) q) a.p

private theorem inverse_node (h : Correct σ x a) (nz : basis σ ≠ 0)
    {i : ℕ} {u : ℤ} (eq : a.p = .node i u .nil) :
    Correct σ (x⁻¹) (signedUnit a i u) := by
  intro ok
  let m := i % 65536
  let n := i / (65536^2)
  let t := max m n
  let b := 2*(a.d+t)
  let v := (a.d+t-m)+(a.d+t-n)*65536^2
  change (a.ok && decide (0 < u) && (i == m+n*65536^2) && decide (a.b+b < 65536)) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨ha,hu⟩,hi⟩,small⟩ := ok
  obtain ⟨hs,cap,hx⟩ := h ha
  rw [eq] at cap hx
  have cm : Good a.b i := cap.1
  have w : b < 65536 := by omega
  obtain ⟨cv,cvsum⟩ := complement m n i t a.d (le_max_left _ _) (le_max_right _ _) hi w
  have pv : value σ i * value σ v = basis σ ^ (a.d+t) := by
    rw [← value_add σ cm cv small]
    exact cvsum.symm ▸ (shift σ (a.d+t) (by rw [Nat.mul_comm]; exact w)).2
  have ni : value σ i ≠ 0 := left_ne_zero_of_mul (pv.symm ▸ pow_ne_zero _ nz)
  have nu : u.toNat ≠ 0 := by omega
  have cast : (u.toNat : F) = (u:F) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hu.le]
  have nu' : (u:F) ≠ 0 := cast ▸ (Nat.cast_ne_zero.mpr nu)
  change (u:F) * value σ i + 0 = _ at hx
  rw [add_zero] at hx
  have nx : x ≠ 0 := by
    intro zero
    rw [zero,zero_mul,zero_mul] at hx
    exact mul_ne_zero nu' ni hx
  refine ⟨nu,⟨cv,trivial⟩,?_⟩
  change ((a.s:ℤ):F) * value σ v + 0 = x⁻¹ * (u.toNat:F) * basis σ ^ t
  rw [add_zero,Int.cast_natCast,cast]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nx (pow_ne_zero a.d nz)) ni)
  calc
    _ = x * (a.s:F) * basis σ ^ a.d * (value σ i * value σ v) := by ring
    _ = (u:F) * value σ i * basis σ ^ (a.d+t) := by rw [← hx,pv]
    _ = _ := by rw [pow_add]; field_simp; ring

theorem Correct.inverse (h : Correct σ x a) (nz : basis σ ≠ 0) :
    Correct σ (x⁻¹) a.inverse := by
  unfold Data.inverse
  cases eq : a.p with
  | nil => intro ok; contradiction
  | node i u q =>
    cases q with
    | nil => exact inverse_node h nz eq
    | node => intro ok; contradiction

end QSR.Integration.Ord.AxisField.Lower.PackT
