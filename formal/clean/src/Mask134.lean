import Tiny134
import Factor134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


noncomputable def testFactor134 (n i j k : ℕ) : Bool :=
  decide (n + (if k=1 then 1 else 0) ≤ digit i 1 ∧
    (if k=9 then 1 else 0) ≤ digit i 9 ∧
    (if j=12 then 1 else 0)+(if k=12 then 1 else 0) ≤ digit i 12 ∧
    (if j=13 then 1 else 0)+(if k=13 then 1 else 0) ≤ digit i 13)

noncomputable def mask134 (n i : ℕ) : Bool :=
  [12,13].any (fun j => [1,9,12,13].any (testFactor134 n i j))

noncomputable def keep134 (n : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r => if mask134 n i then r else Raw.node i u r)

noncomputable def check134 (n : ℕ) (p : Form65) : Bool :=
  p.code.ok && Pack.empty (imag131 (keep134 n p.code.p))

structure Center134 (O : ValuationSubring K) (σ : ℕ → K) (s : K) : Prop where
  mem : ∀ j, σ j ∈ O
  sq : σ 0 ^ 2 = -1
  ng : σ 1 ≠ 0
  sg : Reduces O (σ 1) 0
  sa : Reduces O (σ 9) 0
  sx : Reduces O (σ 12) 0
  sz : Reduces O (σ 13) 0
  ix : σ 12/s ∈ O
  iz : σ 13/s ∈ O

variable {O : ValuationSubring K} {σ : ℕ → K} {s : K}

theorem Center134.mono (c : Center134 O σ s) {n i : ℕ} (h : mask134 n i = true) :
    Tiny134 O (σ 1^n*s) (Pack.value σ i) := by
  unfold mask134 at h
  obtain ⟨j,hj,r⟩ := List.any_eq_true.mp h
  obtain ⟨k,hk,x⟩ := List.any_eq_true.mp r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj hk
  obtain ⟨p,q,w,t⟩ := of_decide_eq_true x
  obtain ⟨y,hy,e⟩ := factor134 c.mem i n j k hj hk p q w t
  rw [e]
  apply Tiny134.term c.ng _ _ hy
  · rcases hj with rfl|rfl
    · exact c.ix
    · exact c.iz
  · rcases hk with rfl|rfl|rfl|rfl
    · exact c.sg
    · exact c.sa
    · exact c.sx
    · exact c.sz

theorem Center134.discard (c : Center134 O σ s) (n : ℕ) (p : Raw) :
    Tiny134 O (σ 1^n*s) (p.meaning σ-(keep134 n p).meaning σ) := by
  induction p with
  | nil =>
    change Tiny134 O _ (0-0)
    unfold Tiny134
    rw [sub_self,zero_div]
    exact Reduces.zero O
  | node i u p ih =>
    change Tiny134 O _ ((Raw.node i u p).meaning σ -
      (if mask134 n i then keep134 n p else Raw.node i u (keep134 n p)).meaning σ)
    split
    · next drop =>
      rw [Raw.mn,add_sub_assoc]
      exact ((c.mono drop).mul (intCast_mem O.toSubring u)).add ih
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub]
      exact ih

theorem Center134.sound (c : Center134 O σ s) {n : ℕ} {p : Form65}
    (test : check134 n p = true) : Tiny134 O (σ 1^n*s) (p.eval σ) := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 (keep134 n p.code.p) = .nil := by
    cases h : imag131 (keep134 n p.code.p) with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 c.sq (keep134 n p.code.p)
  rw [hp] at eq
  have raw := c.discard n p.code.p
  rw [← eq,form_code131 σ p ok] at raw
  change Tiny134 O _ (p.eval σ - 0) at raw
  rwa [sub_zero] at raw

end QSR.Integration.Ord.AxisField.Lower

