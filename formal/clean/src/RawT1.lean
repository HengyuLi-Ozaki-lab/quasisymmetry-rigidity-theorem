import MonoT1
/-! Sparse numerator operations. No sortedness is used in the soundness
proof. Order affects only the ability of the checker to cancel entries. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}


inductive Raw
  | nil
  | node (index : ℕ) (coeff : ℤ) (rest : Raw)

namespace Raw
variable {p q : Raw} {b d i j : ℕ} {u v : ℤ}

noncomputable def meaning (σ : ℕ → F) : Raw → F :=
  @Raw.rec (fun _ => F) 0 (fun i u _ r => (u:F)*value σ i+r)
noncomputable def cap (b : ℕ) : Raw → Prop :=
  @Raw.rec (fun _ => Prop) True (fun i _ _ r => Good b i ∧ r)
theorem mn (σ : ℕ → F) (i : ℕ) (u : ℤ) (p : Raw) :
    meaning σ (.node i u p) = (u:F)*value σ i+meaning σ p := rfl

noncomputable def cons (i : ℕ) (u : ℤ) (p : Raw) : Raw := if u == 0 then p else .node i u p

def plus (p : Raw) : Raw → Raw :=
  @Raw.rec (fun _ => Raw → Raw) id
    (fun i x r rec₁ q => @Raw.rec (fun _ => Raw) (.node i x r)
      (fun j y s rec₂ =>
        if i < j then .node i x (rec₁ (.node j y s))
        else if j < i then .node j y rec₂
        else cons i (x+y) (rec₁ s)) q) p

def times (m : ℕ) (a : ℤ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r => .node (m+i) (a*u) r)

def mul (p q : Raw) : Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r => (times i u q).plus r) p

theorem cap.mono (h : p.cap b) (e : b ≤ d) : p.cap d := by
  induction p with
  | nil => trivial
  | node i u p ih => exact ⟨h.1.mono e,ih h.2⟩

theorem cons_spec (σ : ℕ → F) (i : ℕ) (u : ℤ) (p : Raw) :
    meaning σ (cons i u p) = (u:F) * value σ i + meaning σ p := by
  unfold cons
  split
  · next h => simp [eq_of_beq h]
  · rfl

theorem plus_spec (σ : ℕ → F) (p q : Raw) :
    meaning σ (p.plus q) = meaning σ p + meaning σ q := by
  induction p generalizing q with
  | nil => exact (zero_add _).symm
  | node i u p ih =>
    induction q with
    | nil => exact (add_zero _).symm
    | node j v q jh =>
      change meaning σ (if i < j then node i u (p.plus (node j v q))
        else if j < i then node j v ((node i u p).plus q)
        else cons i (u+v) (p.plus q)) = _
      split
      · rw [mn,ih,mn,mn]; ring
      · next hij =>
        split
        · rw [mn,jh,mn,mn]; ring
        · next hji =>
          have e : j = i := by omega
          subst j
          rw [cons_spec,Int.cast_add,ih,mn,mn]
          ring

theorem plus_cap (hp : p.cap b) (hq : q.cap b) : (p.plus q).cap b := by
  induction p generalizing q with
  | nil => exact hq
  | node i u p ih =>
    induction q with
    | nil => exact hp
    | node j v q jh =>
      change cap b (if i < j then node i u (p.plus (node j v q))
        else if j < i then node j v ((node i u p).plus q)
        else cons i (u+v) (p.plus q))
      split
      · exact ⟨hp.1,ih hp.2 hq⟩
      · split
        · exact ⟨hq.1,jh hq.2⟩
        · unfold cons
          split
          · exact ih hp.2 hq.2
          · exact ⟨hp.1,ih hp.2 hq.2⟩

theorem times_spec (σ : ℕ → F) (hi : Good d i) (u : ℤ) (h : p.cap b)
    (le : d+b < 65536) :
    meaning σ (times i u p) = (u:F)*value σ i*meaning σ p ∧
      (times i u p).cap (d+b) := by
  induction p with
  | nil => exact ⟨(mul_zero _).symm,trivial⟩
  | node j v p ih =>
    obtain ⟨eq,c⟩ := ih h.2
    change meaning σ (node (i+j) (u*v) (times i u p)) = _ ∧ _
    refine ⟨?_,good_add hi h.1 le,c⟩
    rw [mn,mn,Int.cast_mul,value_add σ hi h.1 le,eq]
    ring

theorem mul_spec (σ : ℕ → F) (hp : p.cap d) (hq : q.cap b) (le : d+b < 65536) :
    meaning σ (p.mul q) = meaning σ p * meaning σ q ∧ (p.mul q).cap (d+b) := by
  induction p with
  | nil => exact ⟨(zero_mul _).symm,trivial⟩
  | node i u p ih =>
    obtain ⟨eq,c⟩ := ih hp.2
    obtain ⟨eq',c'⟩ := times_spec σ hp.1 u hq le
    change meaning σ ((times i u q).plus (p.mul q)) = _ ∧ _
    refine ⟨?_,plus_cap c' c⟩
    rw [plus_spec,eq,eq',mn,add_mul]

end Raw

end QSR.Integration.Ord.AxisField.Lower.PackT
