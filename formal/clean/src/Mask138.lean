import Assembly137
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000

noncomputable def mask138 (n m i : ℕ) : Bool :=
  decide (n ≤ digit i 9 ∧ m ≤ digit i 13 ∧
    (n < digit i 9 ∨ m < digit i 13))

noncomputable def keep138 (n m : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r => if mask138 n m i then r else Raw.node i u r)

noncomputable def check138 (n m : ℕ) (p : Form65) : Bool :=
  p.code.ok && Pack.empty (imag131 (keep138 n m p.code.p))

structure Side138 (O : ValuationSubring K) (σ : ℕ → K) : Prop where
  mem : ∀ j, σ j ∈ O
  sq : σ 0 ^ 2 = -1
  ng : σ 9 ≠ 0
  nz : σ 13 ≠ 0
  sz : Reduces O (σ 13) 0
  sa : Reduces O (σ 9) 0

variable {O : ValuationSubring K} {σ : ℕ → K}

theorem Side138.mono (c : Side138 O σ) {n m i : ℕ} (h : mask138 n m i = true) :
    Tiny134 O (σ 9^n*σ 13^m) (Pack.value σ i) := by
  let R := ((Finset.range 36).erase 9).erase 13
  have go : 9 ∈ Finset.range 36 := by decide
  have zo : 13 ∈ (Finset.range 36).erase 9 := by decide
  have hr : ∏ j ∈ R, σ j ^ digit i j ∈ O :=
    O.prod_mem (fun j _ => O.pow_mem (c.mem j) _)
  obtain ⟨hn,hm,hp⟩ := of_decide_eq_true h
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
  rw [hb,hj] at hp
  have rz : (0:ResidueField O)^b*0^j = 0 := by
    rcases hp with h|h
    · rw [zero_pow (by omega : b ≠ 0),zero_mul]
    · rw [zero_pow (by omega : j ≠ 0),mul_zero]
  have red := ((c.sa.pow b).mul (c.sz.pow j)).mul
    (Reduces.self (⟨_,hr⟩ : O))
  rw [rz,zero_mul] at red
  unfold Tiny134 Pack.value
  rw [← Finset.mul_prod_erase _ _ go,← Finset.mul_prod_erase _ _ zo,
    hb,hj,pow_add,pow_add]
  convert red using 1
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ c.ng) (pow_ne_zero _ c.nz))]
  ring

theorem Side138.discard (c : Side138 O σ) (n m : ℕ) (p : Raw) :
    Tiny134 O (σ 9^n*σ 13^m) (p.meaning σ-(keep138 n m p).meaning σ) := by
  induction p with
  | nil =>
    change Tiny134 O _ (0-0)
    unfold Tiny134
    rw [sub_self,zero_div]
    exact Reduces.zero O
  | node i u p ih =>
    change Tiny134 O _ ((Raw.node i u p).meaning σ -
      (if mask138 n m i then keep138 n m p else Raw.node i u (keep138 n m p)).meaning σ)
    split
    · next drop =>
      rw [Raw.mn,add_sub_assoc]
      exact ((c.mono drop).mul (intCast_mem O.toSubring u)).add ih
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub]
      exact ih

theorem Side138.sound (c : Side138 O σ) {n m : ℕ} {p : Form65}
    (test : check138 n m p = true) : Tiny134 O (σ 9^n*σ 13^m) (p.eval σ) := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 (keep138 n m p.code.p) = .nil := by
    cases h : imag131 (keep138 n m p.code.p) with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 c.sq (keep138 n m p.code.p)
  rw [hp] at eq
  have raw := c.discard n m p.code.p
  rw [← eq,form_code131 σ p ok] at raw
  change Tiny134 O _ (p.eval σ - 0) at raw
  rwa [sub_zero] at raw

end QSR.Integration.Ord.AxisField.Lower


