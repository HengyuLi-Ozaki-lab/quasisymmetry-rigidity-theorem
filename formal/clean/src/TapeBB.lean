import LayersBB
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

structure Chunk where
  ok : Bool
  deg : ℕ
  body : Raw

noncomputable def Chunk.read (x : Form65) := Chunk.mk x.code.ok x.code.b x.code.p
noncomputable def Chunk.pair (n : ℕ) (p q : Form65) :=
  Chunk.mk (p.code.ok && q.code.ok && decide (p.code.b+q.code.b<65536))
    (p.code.b+q.code.b) (product n p.code.p q.code.p)

noncomputable def Chunk.add (p q : Chunk) :=
  Chunk.mk (p.ok && q.ok) (max p.deg q.deg) (p.body.plus q.body)

noncomputable def Chunk.sub (p q : Chunk) :=
  Chunk.mk (p.ok && q.ok && decide (q.deg<65536)) (max p.deg q.deg)
    (p.body.plus (Raw.times 0 (-1) q.body))

inductive Tape where
  | term (p : Form65)
  | pair (p q : Form65)
  | add (x y : Tape)
  | sub (x y : Tape)

noncomputable def Tape.exact : Tape → Form65 :=
  @Tape.rec (fun _ => Form65) id Form65.mul
    (fun _ _ x y => .add x y) (fun _ _ x y => subHW1j x y)

noncomputable def Tape.read (n : ℕ) : Tape → Chunk :=
  @Tape.rec (fun _ => Chunk) Chunk.read (Chunk.pair n)
    (fun _ _ x y => x.add y) (fun _ _ x y => x.sub y)

theorem At.eval (c : At O σ ρ) (t : Tape) (h : (t.read n).ok=true) :
    Tiny134 O (ρ^n) (t.exact.eval σ-(t.read n).body.meaning σ) ∧
      (t.read n).body.cap (t.read n).deg := by
  induction t with
  | term p =>
    change p.code.ok=true at h
    refine ⟨?_,(Form65.code_spec σ p h).2.1⟩
    change Tiny134 O _ (p.eval σ-p.code.p.meaning σ)
    rw [form_code131 _ _ h,sub_self]
    exact Tiny134.zero140 _ _
  | pair p q =>
    change (p.code.ok && q.code.ok && decide (p.code.b+q.code.b<65536))=true at h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h₀
    have r := c.truncated n (Form65.code_spec σ p hp).2.1
      (Form65.code_spec σ q hq).2.1 (of_decide_eq_true h₁)
    rw [form_code131 _ _ hp,form_code131 _ _ hq] at r
    exact r
  | add x y hx hy =>
    obtain ⟨tx,kx⟩ := hx (Bool.and_eq_true_iff.mp h).1
    obtain ⟨ty,ky⟩ := hy (Bool.and_eq_true_iff.mp h).2
    refine ⟨?_,Raw.plus_cap (kx.mono (le_max_left _ _)) (ky.mono (le_max_right _ _))⟩
    change Tiny134 O _ (x.exact.eval σ+y.exact.eval σ-
      ((x.read n).body.plus (y.read n).body).meaning σ)
    rw [Raw.plus_spec,add_sub_add_comm]
    exact tx.add ty
  | sub x y hx hy =>
    obtain ⟨s,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨tx,kx⟩ := hx (Bool.and_eq_true_iff.mp s).1
    obtain ⟨ty,ky⟩ := hy (Bool.and_eq_true_iff.mp s).2
    have l : 0+(y.read n).deg<65536 := by rw [zero_add];exact of_decide_eq_true hb
    obtain ⟨eq,k⟩ := Raw.times_spec σ good_zero (-1) ky l
    rw [zero_add] at k
    refine ⟨?_,Raw.plus_cap (kx.mono (le_max_left _ _)) (k.mono (le_max_right _ _))⟩
    change Tiny134 O _ ((subHW1j x.exact y.exact).eval σ-
      ((x.read n).body.plus (Raw.times 0 (-1) (y.read n).body)).meaning σ)
    rw [subHW1j_eval,Raw.plus_spec,eq,value_zero,Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,
      ←sub_eq_add_neg,sub_sub_sub_comm]
    exact tx.sub ty

noncomputable def clean (n : ℕ) (x : Tape) :=
  (x.read n).ok && Pack.empty (imag131 (head n (x.read n).body))

theorem At.erase (c : At O σ ρ) (p : Raw)
    (h : Pack.empty (imag131 (head n p))=true) :
    Tiny134 O (ρ^n) (p.meaning σ) := by
  have z : imag131 (head n p)=.nil := by
    cases e : imag131 (head n p) with
    | nil => rfl
    | node => rw [e] at h;exact False.elim (Bool.false_ne_true h)
  have t := c.upper n p
  rw [←imag_spec131 c.sq (head n p),z] at t
  change Tiny134 O _ (p.meaning σ-0) at t
  rwa [sub_zero] at t

theorem At.sound (c : At O σ ρ) {t : Tape}
    (h : clean n t=true) : Tiny134 O (ρ^n) (t.exact.eval σ) := by
  obtain ⟨ok,zero⟩ := Bool.and_eq_true_iff.mp h
  have q := (c.eval t ok).1.add (c.erase _ zero)
  rwa [sub_add_cancel] at q

end CutBB

end QSR.Integration.Ord.AxisField.Lower.OriginAS
