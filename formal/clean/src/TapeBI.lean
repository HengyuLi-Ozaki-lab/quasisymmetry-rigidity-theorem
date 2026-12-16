import CroppedBI
import TapeBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
open CutBB
variable {O : ValuationSubring K} {θ ρ C x y u v : K} {σ τ : ℕ → K}
variable {n j i a b : ℕ} {p q : Raw}

theorem Window.read (c : Window O σ τ C ρ θ) (t : Tape) (h : (t.read n).ok=true) :
    Tiny134 O (θ*ρ^n) ((t.exact.eval σ-(t.read n).body.meaning σ)-
      (t.exact.eval τ-(t.read n).body.meaning τ)) := by
  induction t with
  | term p =>
    change p.code.ok=true at h
    change Tiny134 O _ ((p.eval σ-p.code.p.meaning σ)-(p.eval τ-p.code.p.meaning τ))
    rw [form_code131 σ p h,form_code131 τ p h,sub_self,sub_self,sub_self]
    exact Tiny134.zero140 _ _
  | pair p q =>
    change (p.code.ok && q.code.ok && decide (p.code.b+q.code.b<65536))=true at h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h₀
    have r := c.cropped n (Form65.code_spec σ p hp).2.1
      (Form65.code_spec σ q hq).2.1 (of_decide_eq_true h₁)
    rw [form_code131 σ p hp,form_code131 σ q hq,form_code131 τ p hp,form_code131 τ q hq] at r
    exact r
  | add x y hx hy =>
    have tx := hx (Bool.and_eq_true_iff.mp h).1
    have ty := hy (Bool.and_eq_true_iff.mp h).2
    change Tiny134 O _ ((x.exact.eval σ+y.exact.eval σ-
      ((x.read n).body.plus (y.read n).body).meaning σ)-
      (x.exact.eval τ+y.exact.eval τ-((x.read n).body.plus (y.read n).body).meaning τ))
    simp only [Raw.plus_spec]
    convert tx.add ty using 1
    ring
  | sub x y hx hy =>
    obtain ⟨s,hb⟩ := Bool.and_eq_true_iff.mp h
    have tx := hx (Bool.and_eq_true_iff.mp s).1
    have ty := hy (Bool.and_eq_true_iff.mp s).2
    have ky := (c.first.eval y (n:=n) (Bool.and_eq_true_iff.mp s).2).2
    have l : 0+(y.read n).deg<65536 := by rw [zero_add];exact of_decide_eq_true hb
    have eq := (Raw.times_spec σ good_zero (-1) ky l).1
    have er := (Raw.times_spec τ good_zero (-1) ky l).1
    change Tiny134 O _ (((subHW1j x.exact y.exact).eval σ-
      ((x.read n).body.plus (Raw.times 0 (-1) (y.read n).body)).meaning σ)-
      ((subHW1j x.exact y.exact).eval τ-
      ((x.read n).body.plus (Raw.times 0 (-1) (y.read n).body)).meaning τ))
    simp only [subHW1j_eval,Raw.plus_spec,eq,er,value_zero,Int.cast_neg,Int.cast_one]
    convert tx.sub ty using 1
    ring

theorem Window.soundTape (c : Window O σ τ C ρ θ) {t : Tape}
    (h : clean n t=true) : Tiny134 O (θ*ρ^n) (t.exact.eval σ-t.exact.eval τ) := by
  obtain ⟨ok,hp⟩ := Bool.and_eq_true_iff.mp h
  have z : imag131 (head n (t.read n).body)=.nil := by
    cases a : imag131 (head n (t.read n).body) with
    | nil => rfl
    | node => rw [a] at hp;exact False.elim (Bool.false_ne_true hp)
  have a := c.rest n (t.read n).body
  rw [←imag_spec131 c.sq (head n (t.read n).body),
    ←imag_spec131 c.sq' (head n (t.read n).body),z] at a
  change Tiny134 O _ (((t.read n).body.meaning σ-0)-((t.read n).body.meaning τ-0)) at a
  rw [sub_zero,sub_zero] at a
  convert (c.read t ok).add a using 1
  ring

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
