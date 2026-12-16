import Start65
/-! Normalize powers of the zeroth slot under the exact relation Q² = 8. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

noncomputable def squareIndex65 (i : ℕ) : ℕ := i / 65536 * 65536 + i % 65536 % 2

noncomputable def squareRaw65 : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r =>
    (Raw.cons (squareIndex65 i) (u * (8:ℤ)^(i % 65536 / 2)) .nil).plus r)

noncomputable def zero65 (p : Pack.Data) : Bool := p.ok && Pack.empty (squareRaw65 p.p)

variable {F : Type} [Field F] {σ : ℕ → F}

theorem squareDigit65 (m j : ℕ) (hj : j ≠ 0) :
    digit (squareIndex65 m) j = digit m j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h : squareIndex65 m / 65536 = m / 65536 := by
    unfold squareIndex65
    omega
  unfold digit
  rw [pow_succ', ← Nat.div_div_eq_div_mul, h, Nat.div_div_eq_div_mul]

theorem squareValue65 (hq : σ 0 ^ 2 = 8) (m : ℕ) :
    (8:F)^(m % 65536 / 2) * Pack.value σ (squareIndex65 m) = Pack.value σ m := by
  have hz : 0 ∈ Finset.range 36 := by decide
  have hm : digit m 0 = 2 * (m % 65536 / 2) + digit (squareIndex65 m) 0 := by
    simp only [digit, pow_zero, Nat.div_one, squareIndex65]
    omega
  have hp : ∏ i ∈ (Finset.range 36).erase 0, σ i ^ digit (squareIndex65 m) i =
      ∏ i ∈ (Finset.range 36).erase 0, σ i ^ digit m i := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [squareDigit65 m i (Finset.mem_erase.mp hi).1]
  unfold Pack.value
  rw [← Finset.mul_prod_erase _ (fun i => σ i ^ digit (squareIndex65 m) i) hz,
    ← Finset.mul_prod_erase _ (fun i => σ i ^ digit m i) hz, hp, hm, pow_add, pow_mul, hq, mul_assoc]

theorem squareRaw65_spec (hq : σ 0 ^ 2 = 8) (p : Raw) :
    (squareRaw65 p).meaning σ = p.meaning σ := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change ((Raw.cons (squareIndex65 i) (u * (8:ℤ)^(i%65536/2)) .nil).plus
      (squareRaw65 p)).meaning σ = _
    rw [Raw.plus_spec, Raw.cons_spec, ih, Raw.mn, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, mul_assoc, squareValue65 hq]
    change (u:F) * Pack.value σ i + 0 + _ = _
    rw [add_zero]

theorem zero65_spec [CharZero F] {x : F} {p : Pack.Data} (val : Pack.Correct σ x p)
    (nz : Pack.basis σ ≠ 0) (hq : σ 0 ^ 2 = 8) (test : zero65 p = true) : x = 0 := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨s,_,eq⟩ := val ok
  have hp : squareRaw65 p.p = .nil := by
    cases h : squareRaw65 p.p with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  rw [← squareRaw65_spec hq, hp] at eq
  have sn : (p.s:F) ≠ 0 := Nat.cast_ne_zero.mpr s
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (show x*(p.s:F)*basis σ^p.d=0 from eq.symm)).resolve_right
    (pow_ne_zero _ nz))).resolve_right sn

end QSR.Integration.Ord.AxisField.Fast
