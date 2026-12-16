import FinishGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
attribute [local instance] czW1f

structure Dual where
  re : PackT.Data
  im : PackT.Data

namespace Dual
noncomputable def lift (u : PackT.Data) : Dual := ⟨u, .lit 0⟩
noncomputable def rotate (p : Dual) : Dual := ⟨p.im.neg,p.re⟩
noncomputable def plus (p q : Dual) : Dual := ⟨p.re.plus q.re,p.im.plus q.im⟩
noncomputable def neg (p : Dual) : Dual := ⟨p.re.neg,p.im.neg⟩
noncomputable def prod (p q : Dual) : Dual :=
  ⟨(p.re.mul q.re).plus (p.im.mul q.im).neg,(p.re.mul q.im).plus (p.im.mul q.re)⟩
noncomputable def power (p : Dual) : ℕ → Dual :=
  @Nat.rec (fun _ => Dual) (lift (.lit 1)) (fun _ r => p.prod r)

noncomputable def eval (α : ℕ → Dual) : Term55 → Dual :=
  @Term55.rec (fun _ => Dual) α (fun n => lift (.lit n))
    (fun _ _ a b => a.plus b) (fun _ _ a b => a.prod b)
    (fun _ a => a.neg) (fun _ _ => lift .bad) (fun _ _ => lift .bad)
    (fun _ _ a b => a.plus b.neg) (fun _ _ _ _ => lift .bad)
    (fun _ n u => u.power n)

def Valid (σ : ℕ → K) (i y : K) (p : Dual) : Prop :=
  ∃ a b, Correct σ a p.re ∧ Correct σ b p.im ∧ y=a+i*b

variable {σ : ℕ → K} {i x y : K} {p q : Dual}
theorem cast (i : K) (h : Correct σ x p.re) (f : Correct σ y p.im) : Valid σ i (x+i*y) p :=
  ⟨_,_,h,f,rfl⟩

theorem real (i : K) {d : PackT.Data} (h : Correct σ x d) : Valid σ i x (lift d) := by
  exact ⟨x,0,h,by simpa only [Nat.cast_zero] using Correct.lit σ 0,by rw [mul_zero,add_zero]⟩

theorem Valid.add (u : Valid σ i x p) (v : Valid σ i y q) : Valid σ i (x+y) (p.plus q) := by
  obtain ⟨a,b,ra,rb,rfl⟩ := u
  obtain ⟨c,d,rc,rd,rfl⟩ := v
  exact ⟨_,_,ra.plus rc,rb.plus rd,by ring⟩

theorem Valid.rot (sq : i^2= -1) (u : Valid σ i x p) : Valid σ i (i*x) p.rotate := by
  obtain ⟨a,b,ra,rb,rfl⟩ := u
  exact ⟨_,_,rb.neg,ra,by linear_combination b*sq⟩

theorem Valid.mul (sq : i^2= -1) (u : Valid σ i x p) (v : Valid σ i y q) :
    Valid σ i (x*y) (p.prod q) := by
  obtain ⟨a,b,ra,rb,rfl⟩ := u
  obtain ⟨c,d,rc,rd,rfl⟩ := v
  exact ⟨_,_,(ra.mul rc).plus (rb.mul rd).neg,(ra.mul rd).plus (rb.mul rc),by linear_combination b*d*sq⟩

theorem Valid.neg (u : Valid σ i x p) : Valid σ i (-x) p.neg := by
  obtain ⟨a,b,ra,rb,rfl⟩ := u
  exact ⟨_,_,ra.neg,rb.neg,by ring⟩

theorem Valid.pow (sq : i^2= -1) (u : Valid σ i x p) (n : ℕ) : Valid σ i (x^n) (p.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact real i (by simpa only [Nat.cast_one] using Correct.lit σ 1)
  | succ n ih => rw [pow_succ'];exact u.mul sq ih

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining}

noncomputable def goodExpr : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun n => decide (n<57)) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ a b => a && b) (fun _ _ _ _ => false) (fun _ _ a => a)

theorem subst (sq : i^2= -1) {α : ℕ → Dual} (ok : ∀ n, n<57 → Valid σ i (symbolW0q h r n) (α n))
    (t : Term55) (good : goodExpr t=true) : Valid σ i (readW0q h r t) (eval α t) := by
  induction t with
  | atom n => exact ok n (of_decide_eq_true good)
  | lit n => exact real i (Correct.lit σ n)
  | add _ _ a b =>
    obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp good
    exact (a a₁).add (b b₁)
  | mul _ _ a b =>
    obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp good
    exact (a a₁).mul sq (b b₁)
  | neg _ a => exact (a good).neg
  | sub t v a b =>
    obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp good
    change Valid _ _ (readW0q h r t - readW0q h r v) _
    rw [sub_eq_add_neg]
    exact (a a₁).add (b b₁).neg
  | pow t n a => exact (a good).pow sq n
  | inv | div | der => exact False.elim (Bool.false_ne_true good)
end Dual
end QSR.Integration.Ord.AxisField.Lower.ShearGd
