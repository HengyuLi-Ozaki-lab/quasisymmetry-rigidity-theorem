import GradedBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

namespace CutBB
variable {O : ValuationSubring K} {σ : ℕ → K} {ρ C : K} {n j i a b : ℕ}
variable {x y : K} {p q : Raw}

noncomputable def cost (m : ℕ) :=
  2*digit m 9 + digit m 10 + 2*digit m 11 + 2*digit m 12 + digit m 13 +
  2*digit m 15 + 2*digit m 16 + 2*digit m 17

theorem cost_eq (m : ℕ) : cost m=cost63 wt m 36 := by
  change cost m=0+wt 0*digit m 0+wt 1*digit m 1+wt 2*digit m 2+wt 3*digit m 3+wt 4*digit m 4+wt 5*digit m 5+wt 6*digit m 6+wt 7*digit m 7+wt 8*digit m 8+wt 9*digit m 9+wt 10*digit m 10+wt 11*digit m 11+wt 12*digit m 12+wt 13*digit m 13+wt 14*digit m 14+wt 15*digit m 15+wt 16*digit m 16+wt 17*digit m 17+wt 18*digit m 18+wt 19*digit m 19+wt 20*digit m 20+wt 21*digit m 21+wt 22*digit m 22+wt 23*digit m 23+wt 24*digit m 24+wt 25*digit m 25+wt 26*digit m 26+wt 27*digit m 27+wt 28*digit m 28+wt 29*digit m 29+wt 30*digit m 30+wt 31*digit m 31+wt 32*digit m 32+wt 33*digit m 33+wt 34*digit m 34+wt 35*digit m 35
  simp [wt,cost]

noncomputable def head (k : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u _ r => if cost i ≤ k then .node i u r else r)

noncomputable def shell (k : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u _ r => if cost i = k then .node i u r else r)

theorem cap_head (k : ℕ) (h : p.cap a) : (head k p).cap a := by
  induction p with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap a (if cost i ≤ k then .node i u (head k p) else head k p)
    split
    · exact ⟨h.1,ih h.2⟩
    · exact ih h.2

theorem cap_shell (k : ℕ) (h : p.cap a) : (shell k p).cap a := by
  induction p with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap a (if cost i = k then .node i u (shell k p) else shell k p)
    split
    · exact ⟨h.1,ih h.2⟩
    · exact ih h.2

theorem head_zero (p : Raw) : head 0 p=shell 0 p := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change (if cost i ≤ 0 then Raw.node i u (head 0 p) else head 0 p) =
      (if cost i = 0 then Raw.node i u (shell 0 p) else shell 0 p)
    simp only [ih,Nat.le_zero]

theorem head_succ (k : ℕ) (p : Raw) :
    (head (k+1) p).meaning σ=(head k p).meaning σ+(shell (k+1) p).meaning σ := by
  induction p with
  | nil => exact (zero_add _).symm
  | node i u p ih =>
    change Raw.meaning σ (if cost i ≤ k+1 then .node i u (head (k+1) p) else head (k+1) p) =
      Raw.meaning σ (if cost i ≤ k then .node i u (head k p) else head k p) +
      Raw.meaning σ (if cost i = k+1 then .node i u (shell (k+1) p) else shell (k+1) p)
    split_ifs <;> first | omega | (simp only [Raw.mn,ih] <;> ring)

structure At (O : ValuationSubring K) (σ : ℕ → K) (ρ : K) : Prop where
  nr : ρ≠0
  sr : Reduces O ρ 0
  sq : σ 0^2= -1
  val : ∀ j, j<36 → σ j/ρ^wt j ∈ O

theorem frame_at (c : Frame O σ dblBB 9 C ρ) : At O σ ρ := by
  refine ⟨c.nr,c.sr,c.sq,?_⟩
  intro j h
  have e := O.toSubring.mul_mem (O.pow_mem c.ic (mark 9 j)) (c.bound j h)
  rw [←mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero _ c.nc),dblBB,Nat.mul_comm 2,
    pow_mul,←div_pow] at e
  cases O.mem_or_inv_mem (σ j/ρ^wt j) with
  | inl m => exact m
  | inr m =>
    by_cases z : σ j/ρ^wt j=0
    · rw [z];exact O.zero_mem
    have t := O.toSubring.mul_mem e m
    rwa [sq,mul_inv_cancel_right₀ z] at t

theorem At.mono (c : At O σ ρ) (m : ℕ) :
    Pack.value σ m/ρ^cost m∈O := by
  have u : ∏ j ∈ Finset.range 36, (σ j/ρ^wt j)^digit m j∈O :=
    O.prod_mem (fun j hj => O.pow_mem (c.val j (Finset.mem_range.mp hj)) _)
  simp only [div_pow,← pow_mul,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum] at u
  rw [←cost_sumx,←cost_eq] at u
  exact u

theorem At.excess (c : At O σ ρ) {m : ℕ} (h : j<cost m) :
    Tiny134 O (ρ^j) (Pack.value σ m) := by
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ cost m from h)
  have t := c.mono m
  rw [e,pow_add,←div_div] at t
  have v := O.toSubring.mul_mem t (O.pow_mem (as_member c.sr) b)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ c.nr),pow_succ,←div_div] at v
  have q := smulW1f c.sr v
  rw [mul_div_cancel₀ _ c.nr] at q
  exact q

theorem At.upper (c : At O σ ρ) (n : ℕ) (p : Raw) :
    Tiny134 O (ρ^n) (p.meaning σ-(head n p).meaning σ) := by
  induction p with
  | nil => change Tiny134 O _ (0-0);rw [sub_zero];exact Tiny134.zero140 _ _
  | node i u p ih =>
    change Tiny134 O (ρ^n) ((Raw.node i u p).meaning σ -
      (if cost i ≤ n then Raw.node i u (head n p) else head n p).meaning σ)
    split
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub]
      exact ih
    · next h =>
      rw [Raw.mn,add_sub_assoc]
      exact ((c.excess (Nat.lt_of_not_ge h)).num u).add ih

theorem At.equal (c : At O σ ρ) (n : ℕ) (p : Raw) :
    (shell n p).meaning σ/ρ^n∈O := by
  induction p with
  | nil => change (0:K)/_∈O;rw [zero_div];exact O.zero_mem
  | node i u p ih =>
    change Raw.meaning σ (if cost i = n then .node i u (shell n p) else shell n p) / ρ^n ∈ O
    split
    · next h =>
      rw [Raw.mn,add_div,mul_div_assoc]
      exact O.toSubring.add_mem (O.toSubring.mul_mem (intCast_mem O.toSubring u)
        (by rw [←h];exact c.mono _)) ih
    · exact ih

end CutBB

end QSR.Integration.Ord.AxisField.Lower.OriginAS
