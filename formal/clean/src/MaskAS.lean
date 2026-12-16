import AttachAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

/- Squared weights let us work without choosing a square root in the valued field.
   A secondary factor C marks an exact common factor in one slot. -/
noncomputable def mark (n j : ℕ) := if j = n then 2 else 0

noncomputable def mask (wt : ℕ → ℕ) (v k n m : ℕ) : Bool :=
  decide (2*k ≤ cost63 (mark v) m 36 ∧ 2*n < cost63 wt m 36)

noncomputable def keep (wt : ℕ → ℕ) (v k n : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u _ r => if mask wt v k n i then r else .node i u r)

noncomputable def check (wt : ℕ → ℕ) (v k n : ℕ) (p : Form65) : Bool :=
  p.code.ok && Pack.empty (imag131 (keep wt v k n p.code.p))

structure Frame (O : ValuationSubring K) (σ : ℕ → K) (wt : ℕ → ℕ) (v : ℕ) (C R : K) : Prop where
  nr : R≠0
  nc : C≠0
  ic : C∈O
  sr : Reduces O R 0
  sq : σ 0 ^ 2 = -1
  bound : ∀ j : ℕ, j<36 → (σ j)^2 / (C^mark v j * R^wt j)∈O

variable {O : ValuationSubring K} {σ : ℕ → K} {wt : ℕ → ℕ} {v k n : ℕ} {C R x : K}

theorem of_square (h : Reduces O (x^2) 0) : Reduces O x 0 := by
  cases O.mem_or_inv_mem x with
  | inr ux =>
    by_cases z : x=0
    · rw [z];exact Reduces.zero O
    have s := smulW1f h ux
    rwa [sq,mul_inv_cancel_right₀ z] at s
  | inl ix =>
    let t : O := ⟨_,ix⟩
    have u : Reduces O x (residue O t) := Reduces.self t
    have q : (residue O t)^2=0 := (u.pow 2).unique h
    rwa [sq_eq_zero_iff.mp q] at u

theorem Frame.mono (c : Frame O σ wt v C R) {m : ℕ} (test : mask wt v k n m = true) :
    Tiny134 O (C^k*R^n) (Pack.value σ m) := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true test
  have prod : ∏ j ∈ Finset.range 36, ((σ j)^2/(C^mark v j*R^wt j))^digit m j∈O :=
    O.prod_mem (fun j hj => O.pow_mem (c.bound j (Finset.mem_range.mp hj)) _)
  simp only [div_pow,mul_pow,← pow_mul, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum] at prod
  simp_rw [Nat.mul_comm 2 (digit m _),pow_mul _ _ 2] at prod
  rw [Finset.prod_pow,←cost_sumx,←cost_sumx] at prod
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h2
  rw [hg,hj,pow_add,pow_add] at prod
  have t := smulW1f c.sr (O.toSubring.mul_mem (O.pow_mem c.ic g)
    (O.toSubring.mul_mem (O.pow_mem (as_member c.sr) j) prod))
  apply of_square
  unfold Pack.value
  convert t using 1
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc]
  rw [div_eq_div_iff (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ c.nc) (pow_ne_zero _ c.nr)))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ c.nc) (pow_ne_zero _ c.nc))
      (mul_ne_zero (pow_ne_zero _ c.nr) (pow_ne_zero _ c.nr)))]
  rw [pow_succ R (2*n), Nat.mul_comm 2 n, Nat.mul_comm 2 k,pow_mul,pow_mul]
  ring

theorem Frame.discard (c : Frame O σ wt v C R) (k n : ℕ) (p : Raw) :
    Tiny134 O (C^k*R^n) (p.meaning σ-(keep wt v k n p).meaning σ) := by
  induction p with
  | nil =>
    change Tiny134 O _ (0-0)
    unfold Tiny134
    rw [sub_self,zero_div]
    exact Reduces.zero O
  | node i u p ih =>
    change Tiny134 O _ ((Raw.node i u p).meaning σ -
      (if mask wt v k n i then keep wt v k n p else Raw.node i u (keep wt v k n p)).meaning σ)
    split
    · next drop =>
      rw [Raw.mn,add_sub_assoc]
      exact ((c.mono drop).mul (intCast_mem O.toSubring u)).add ih
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub];exact ih

theorem Frame.sound (c : Frame O σ wt v C R) {p : Form65}
    (test : check wt v k n p = true) : Tiny134 O (C^k*R^n) (p.eval σ) := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 (keep wt v k n p.code.p) = .nil := by
    cases h : imag131 (keep wt v k n p.code.p) with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 c.sq (keep wt v k n p.code.p)
  rw [hp] at eq
  have raw := c.discard k n p.code.p
  rw [← eq,form_code131 σ p ok] at raw
  change Tiny134 O _ (p.eval σ - 0) at raw
  rwa [sub_zero] at raw

end QSR.Integration.Ord.AxisField.Lower.OriginAS
