import Assembly130
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

noncomputable def imag131 : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r =>
    (Raw.cons (squareIndex65 i) (u * (-1:ℤ)^(i % 65536 / 2)) .nil).plus r)

private theorem imagValue131 {σ : ℕ → K} (sq : σ 0 ^ 2 = -1) (m : ℕ) :
    (-1:K)^(m % 65536 / 2) * Pack.value σ (squareIndex65 m) = Pack.value σ m := by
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
    ← Finset.mul_prod_erase _ (fun i => σ i ^ digit m i) hz, hp, hm, pow_add, pow_mul, sq, mul_assoc]

theorem imag_spec131 {σ : ℕ → K} (sq : σ 0 ^ 2 = -1) (p : Raw) :
    (imag131 p).meaning σ = p.meaning σ := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change ((Raw.cons (squareIndex65 i) (u * (-1:ℤ)^(i%65536/2)) .nil).plus
      (imag131 p)).meaning σ = _
    rw [Raw.plus_spec, Raw.cons_spec, ih, Raw.mn, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, mul_assoc, imagValue131 sq]
    change (u:K) * Pack.value σ i + 0 + _ = _
    rw [add_zero]

private theorem form_den131 (f : Form65) : f.code.d = 0 ∧ f.code.s = 1 := by
  induction f with
  | lit | atom => exact ⟨rfl,rfl⟩
  | add a b ha hb =>
    change max a.code.d b.code.d = 0 ∧ Nat.lcm a.code.s b.code.s = 1
    rw [ha.1,hb.1,ha.2,hb.2]
    exact ⟨rfl,rfl⟩
  | mul a b ha hb =>
    change a.code.d+b.code.d = 0 ∧ a.code.s*b.code.s = 1
    rw [ha.1,hb.1,ha.2,hb.2]
    exact ⟨rfl,rfl⟩

theorem form_code131 (σ : ℕ → K) (f : Form65) :
    f.code.ok = true → f.code.p.meaning σ = f.eval σ := by
  intro ok
  obtain ⟨_,_,eq⟩ := Form65.code_spec σ f ok
  obtain ⟨d,s⟩ := form_den131 f
  rwa [s,d,Nat.cast_one,pow_zero,mul_one,mul_one] at eq

end QSR.Integration.Ord.AxisField.Lower
