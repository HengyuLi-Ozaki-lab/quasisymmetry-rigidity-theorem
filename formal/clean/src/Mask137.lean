import Assembly136
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000

noncomputable def mask137 (m i : ℕ) : Bool :=
  decide (m ≤ digit i 13 ∧
    (m < digit i 13 ∨ 0 < digit i 9))

noncomputable def keep137 (m : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r => if mask137 m i then r else Raw.node i u r)

noncomputable def check137 (m : ℕ) (p : Form65) : Bool :=
  p.code.ok && Pack.empty (imag131 (keep137 m p.code.p))

structure Side137 (O : ValuationSubring K) (σ : ℕ → K) : Prop where
  mem : ∀ j, σ j ∈ O
  sq : σ 0 ^ 2 = -1
  ng : σ 1 ≠ 0
  nz : σ 13 ≠ 0
  sz : Reduces O (σ 13) 0
  sa : Reduces O (σ 9) 0

variable {O : ValuationSubring K} {σ : ℕ → K}

theorem Side137.mono (c : Side137 O σ) {m i : ℕ} (h : mask137 m i = true) :
    Tiny134 O (σ 13^m) (Pack.value σ i) := by
  let R := (Finset.range 36).erase 13
  have zo : 13 ∈ Finset.range 36 := by decide
  have ao : 9 ∈ R := by decide
  have hr : ∏ j ∈ R.erase 9, σ j ^ digit i j ∈ O :=
    O.prod_mem (fun j _ => O.pow_mem (c.mem j) _)
  obtain ⟨hm,hp⟩ := of_decide_eq_true h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
  rw [hj] at hp
  have rz : (0:ResidueField O)^j*0^(digit i 9) = 0 := by
    rcases hp with h|h
    · rw [zero_pow (by omega : j ≠ 0),zero_mul]
    · rw [zero_pow h.ne',mul_zero]
  have red := ((c.sz.pow j).mul (c.sa.pow (digit i 9))).mul
    (Reduces.self (⟨_,hr⟩ : O))
  rw [rz,zero_mul] at red
  unfold Tiny134 Pack.value
  rw [← Finset.mul_prod_erase _ _ zo,← Finset.mul_prod_erase _ _ ao,hj,pow_add]
  convert red using 1
  rw [div_eq_iff (pow_ne_zero _ c.nz)]
  ring

theorem Side137.discard (c : Side137 O σ) (m : ℕ) (p : Raw) :
    Tiny134 O (σ 13^m) (p.meaning σ-(keep137 m p).meaning σ) := by
  induction p with
  | nil =>
    change Tiny134 O _ (0-0)
    unfold Tiny134
    rw [sub_self,zero_div]
    exact Reduces.zero O
  | node i u p ih =>
    change Tiny134 O _ ((Raw.node i u p).meaning σ -
      (if mask137 m i then keep137 m p else Raw.node i u (keep137 m p)).meaning σ)
    split
    · next drop =>
      rw [Raw.mn,add_sub_assoc]
      exact ((c.mono drop).mul (intCast_mem O.toSubring u)).add ih
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub]
      exact ih

theorem Side137.sound (c : Side137 O σ) {m : ℕ} {p : Form65}
    (test : check137 m p = true) : Tiny134 O (σ 13^m) (p.eval σ) := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 (keep137 m p.code.p) = .nil := by
    cases h : imag131 (keep137 m p.code.p) with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 c.sq (keep137 m p.code.p)
  rw [hp] at eq
  have raw := c.discard m p.code.p
  rw [← eq,form_code131 σ p ok] at raw
  change Tiny134 O _ (p.eval σ - 0) at raw
  rwa [sub_zero] at raw

end QSR.Integration.Ord.AxisField.Lower

