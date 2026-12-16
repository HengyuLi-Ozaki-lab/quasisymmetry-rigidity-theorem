import TapeBB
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
variable {O : ValuationSubring K} {σ : ℕ → K} {ρ : K}
    {n j k : ℕ} {x f : Form65} {t : Tape}

noncomputable def outer (n : ℕ) (x f : Form65) (t : Tape) :=
  x.code.p.plus (Raw.times 0 (-1) (f.code.p.fast (t.read n).body))

noncomputable def verify (n j k : ℕ) (x f : Form65) (t : Tape) :=
  x.code.ok && f.code.ok && (t.read n).ok &&
    decide (f.code.b+(t.read n).deg<65536) &&
    Pack.empty (imag131 (keep wt 9 k j (outer n x f t)))

theorem At.pull (c : At O σ ρ) (l : Stage O (ρ^2) σ)
    (test : verify n j k x f t=true) :
    let z := (t.read n).body.meaning σ
    Tiny134 O ((σ 9/ρ^2)^k*(ρ^2)^j) (x.eval σ-f.eval σ*z) ∧
      Tiny134 O (ρ^n) (t.exact.eval σ-z) := by
  intro z
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨a,b⟩,u⟩,d⟩,ok⟩ := test
  obtain ⟨v,cap⟩ := c.eval t u
  obtain ⟨e,m⟩ := Raw.fast_spec σ (Form65.code_spec σ f b).2.1 cap d
  obtain ⟨e',_⟩ := Raw.times_spec σ good_zero (-1) m (by rw [zero_add];exact d)
  have full := l.frame.discard k j (outer n x f t)
  have emp : imag131 (keep wt 9 k j (outer n x f t))=.nil := by
    cases eq : imag131 (keep wt 9 k j (outer n x f t)) with
    | nil => rfl
    | node => rw [eq] at ok;exact False.elim (Bool.false_ne_true ok)
  rw [←imag_spec131 c.sq (keep wt 9 k j (outer n x f t)),emp] at full
  rw [outer,Raw.plus_spec,e',e,Int.cast_neg,Int.cast_one,value_zero,mul_one,neg_one_mul,
    ←sub_eq_add_neg,form_code131 _ _ a,form_code131 _ _ b] at full
  change Tiny134 O _ ((x.eval σ-f.eval σ*z)-0) at full
  rw [sub_zero] at full
  exact ⟨full,v⟩

end CutBB

end QSR.Integration.Ord.AxisField.Lower.OriginAS
