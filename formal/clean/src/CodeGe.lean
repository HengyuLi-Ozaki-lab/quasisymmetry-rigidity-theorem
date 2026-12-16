import JetGe
import RowsGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

noncomputable def eval (σ : ℕ → ℂ) : Term55 → ℂ :=
  @Term55.rec (fun _ => ℂ) σ (fun n => (n:ℂ))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0) (fun _ _ a b => a-b)
    (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem eval_spec (σ : ℕ → ℂ) (nz : basis σ≠0) (x : Term55) :
    Correct σ (eval σ x) (runCode x) := by
  induction x with
  | atom i => exact Correct.atom _ i
  | lit n => exact Correct.lit _ n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | inv _ a => exact a.inverse nz
  | der _ a => intro f; contradiction
  | sub x y a b =>
    change Correct _ (eval σ x - eval σ y) _
    rw [sub_eq_add_neg]
    exact a.plus b.neg
  | div x y a b =>
    change Correct _ (eval σ x / eval σ y) _
    rw [div_eq_mul_inv]
    exact a.mul (b.inverse nz)
  | pow x n a => exact a.power n

structure Dual where
  val : PackT.Data
  rate : PackT.Data

namespace Dual
noncomputable def ofTerms (a b : Term55) : Dual := ⟨runCode a,runCode b⟩
noncomputable def lit (n : ℕ) : Dual := ⟨.lit n,.lit 0⟩
noncomputable def neg (a : Dual) : Dual := ⟨a.val.neg,a.rate.neg⟩
noncomputable def add (a b : Dual) : Dual := ⟨a.val.plus b.val,a.rate.plus b.rate⟩
noncomputable def mul (a b : Dual) : Dual :=
  ⟨a.val.mul b.val,(a.rate.mul b.val).plus (a.val.mul b.rate)⟩
noncomputable def power (a : Dual) : ℕ → Dual :=
  @Nat.rec (fun _ => Dual) (.lit 1) (fun _ b => a.mul b)
noncomputable def expand (input : ℕ → Dual) : Expr68 → Dual :=
  @Expr68.rec (fun _ => Dual) input lit (fun _ a => a.neg) (fun _ _ a b => a.mul b)
    (fun _ _ a b => a.add b) (fun _ n a => a.power n)

def Valid (p : Probe h O) (σ : ℕ → ℂ) (x : K) (d : Dual) : Prop :=
  ∃ a v, p.Jet x a v ∧ Correct σ a d.val ∧ Correct σ v d.rate

variable {p : Probe h O} {σ : ℕ → ℂ} {x y : K} {a b : Dual}

theorem terms (nz : basis σ≠0) (t u : Term55) (g : p.Jet x (eval σ t) (eval σ u)) :
    Valid p σ x (ofTerms t u) := ⟨_,_,g,eval_spec σ nz t,eval_spec σ nz u⟩

theorem natural (p : Probe h O) (σ : ℕ → ℂ) (n : ℕ) : Valid p σ n (.lit n) := by
  exact ⟨n,0,p.lit n,Correct.lit σ n,by simpa only [Nat.cast_zero] using Correct.lit σ 0⟩

theorem Valid.neg (u : Valid p σ x a) : Valid p σ (-x) a.neg := by
  obtain ⟨_,_,j,e,v⟩ := u
  exact ⟨_,_,j.neg,e.neg,v.neg⟩

theorem Valid.add (u : Valid p σ x a) (v : Valid p σ y b) :
    Valid p σ (x+y) (a.add b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.add k,e.plus f,w.plus s⟩

theorem Valid.mul (u : Valid p σ x a) (v : Valid p σ y b) :
    Valid p σ (x*y) (a.mul b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.mul k,e.mul f,(w.mul f).plus (e.mul s)⟩

theorem Valid.pow (u : Valid p σ x a) (n : ℕ) :
    Valid p σ (x^n) (a.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show Valid p σ 1 (.lit 1) by simpa only [Nat.cast_one] using natural p σ 1)
  | succ j ih => rw [pow_succ']; exact u.mul ih

theorem evaluate (r : Remaining) (input : ℕ → Dual)
    (ok : ∀ j, Valid p σ (readW0q h r (coord j)) (input j)) (q : Expr68) :
    Valid p σ (source h r q) (expand input q) := by
  induction q with
  | atom i => exact ok i
  | lit n => exact natural p σ n
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n

theorem Valid.zeros (u : Valid p σ x a)
    (tiny : Reduces O (k h*x) 0) (ik : (k h)⁻¹ ∈ O) (mp : p.M/k h∈O) :
    Correct σ 0 a.val ∧ Correct σ 0 a.rate := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have x0 := smulW1f tiny ik
  have x1 := smulW1f tiny mp
  rw [show k h*x*(k h)⁻¹=x by field_simp] at x0
  rw [show k h*x*(p.M/k h)=p.M*x by field_simp;ring] at x1
  obtain ⟨_,_,u,v,z⟩ := u
  obtain ⟨rfl,rfl⟩ := u.constant_value x0 x1
  exact ⟨v,z⟩

end Dual

theorem inferred {σ : ℕ → ℂ} {d : PackT.Data} (nz : basis σ≠0)
    (eq : Correct σ 0 d) (t : Term55) (z : zeroCheck ((runCode t).plus d.neg)=true) :
    eval σ t=0 := by
  have h := (eval_spec σ nz t).plus eq.neg
  rw [neg_zero,add_zero] at h
  exact zero_spec h nz z

end QSR.Integration.Ord.AxisField.Lower.FastGe
