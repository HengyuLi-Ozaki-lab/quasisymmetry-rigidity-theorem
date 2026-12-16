import ShearGy
import InputGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}
variable {x y : K} {x₀ x₁ xq xν y₀ y₁ yq yν : ℂ}
open PackT

structure Cell where
  val : PackT.Data
  first : PackT.Data
  alpha : PackT.Data
  high : PackT.Data

namespace Cell
noncomputable def terms (z a b v : Term55) : Cell :=
  ⟨runCode z,runCode a,runCode b,runCode v⟩
noncomputable def lit (n : ℕ) : Cell := ⟨.lit n,.lit 0,.lit 0,.lit 0⟩
noncomputable def neg (a : Cell) : Cell :=
  ⟨a.val.neg,a.first.neg,a.alpha.neg,a.high.neg⟩
noncomputable def add (a b : Cell) : Cell :=
  ⟨a.val.plus b.val,a.first.plus b.first,a.alpha.plus b.alpha,a.high.plus b.high⟩
noncomputable def mul (a b : Cell) (m : Bool) : Cell :=
  ⟨a.val.mul b.val,
    (a.first.mul b.val).plus (a.val.mul b.first),
    (a.alpha.mul b.val).plus (a.val.mul b.alpha),
    ((a.high.mul b.val).plus (a.val.mul b.high)).plus
      (if m then (a.first.mul b.alpha).plus (a.alpha.mul b.first) else a.alpha.mul b.alpha)⟩
noncomputable def euler (a : Cell) (lo hi : Term55) : Cell :=
  ⟨.lit 0,a.first,(runCode lo).mul a.alpha,(runCode hi).mul a.high⟩
noncomputable def power (a : Cell) (m : Bool) : ℕ → Cell :=
  @Nat.rec (fun _ => Cell) (.lit 1) (fun _ b => a.mul b m)
noncomputable def expand (f : ℕ → Cell) (m : Bool) : Expr68 → Cell :=
  @Expr68.rec (fun _ => Cell) f lit (fun _ a => a.neg)
    (fun _ _ a b => a.mul b m) (fun _ _ a b => a.add b) (fun _ n a => a.power m n)
end Cell

def Valid (p : Reader h O s α D q ν b g) (σ : ℕ → ℂ) (x : K) (d : Cell) : Prop :=
  ∃ a v u t, p.Jet x a v u t ∧ Correct σ a d.val ∧ Correct σ v d.first ∧
    Correct σ u d.alpha ∧ Correct σ t d.high

structure Mode (p : Reader h O s α D q ν b g) (σ : ℕ → ℂ) (flag : Bool)
    (lo hi : Term55) : Prop where
  nz : basis σ≠0
  qb : FastGe.eval σ lo=q
  ub : FastGe.eval σ hi=ν
  h₁ : b=if flag then 1 else 0
  h₂ : g=if flag then 0 else 1

variable {σ : ℕ → ℂ} {flag : Bool} {lo hi : Term55} {u₀ v₀ : Cell}

theorem Mode.terms (u : p.Mode σ flag lo hi) (a k z w : Term55)
    (e : p.Jet x (FastGe.eval σ a) (FastGe.eval σ k) (FastGe.eval σ z) (FastGe.eval σ w)) :
    p.Valid σ x (Cell.terms a k z w) :=
  ⟨_,_,_,_,e,eval_spec σ u.nz a,eval_spec σ u.nz k,eval_spec σ u.nz z,eval_spec σ u.nz w⟩

theorem valid_lit (p : Reader h O s α D q ν b g) (σ : ℕ → ℂ) (n : ℕ) :
    p.Valid σ n (.lit n) := by
  have u : Correct σ 0 (.lit 0) := by simpa only [Nat.cast_zero] using Correct.lit σ 0
  exact ⟨_,_,_,_,p.numeral n,Correct.lit _ _,u,u,u⟩

theorem Valid.neg (u : p.Valid σ x u₀) : p.Valid σ (-x) u₀.neg := by
  obtain ⟨_,_,_,_,j,a,k,z,w⟩ := u
  exact ⟨_,_,_,_,j.neg,a.neg,k.neg,z.neg,w.neg⟩

theorem Valid.add (u : p.Valid σ x u₀) (v : p.Valid σ y v₀) :
    p.Valid σ (x+y) (u₀.add v₀) := by
  obtain ⟨_,_,_,_,j,a,k,z,w⟩ := u
  obtain ⟨_,_,_,_,j',a',k',z',w'⟩ := v
  exact ⟨_,_,_,_,j.add j',a.plus a',k.plus k',z.plus z',w.plus w'⟩

theorem Valid.mul (u : p.Valid σ x u₀) (v : p.Valid σ y v₀) (d : p.Mode σ flag lo hi) :
    p.Valid σ (x*y) (u₀.mul v₀ flag) := by
  obtain ⟨_,_,_,_,j,a,k,z,w⟩ := u
  obtain ⟨_,_,_,_,j',a',k',z',w'⟩ := v
  refine ⟨_,_,_,_,j.mul j',a.mul a',(k.mul a').plus (a.mul k'),
    (z.mul a').plus (a.mul z'),?_⟩
  rw [d.h₁,d.h₂]
  cases flag
  · simp only [Bool.false_eq_true, if_false,zero_mul,add_zero,one_mul]
    exact ((w.mul a').plus (a.mul w')).plus (z.mul z')
  · simp only [if_true,one_mul,zero_mul,add_zero]
    exact ((w.mul a').plus (a.mul w')).plus ((k.mul z').plus (z.mul k'))

theorem Valid.euler (u : p.Valid σ x u₀) (d : p.Mode σ flag lo hi) :
    p.Valid σ (s*D x) (u₀.euler lo hi) := by
  obtain ⟨_,_,_,_,j,a,k,z,w⟩ := u
  have eq := eval_spec σ d.nz lo
  have eu := eval_spec σ d.nz hi
  rw [d.qb] at eq
  rw [d.ub] at eu
  exact ⟨_,_,_,_,j.euler,by simpa only [Nat.cast_zero] using Correct.lit σ 0,k,eq.mul z,eu.mul w⟩

theorem Valid.power (u : p.Valid σ x u₀) (d : p.Mode σ flag lo hi) (n : ℕ) :
    p.Valid σ (x^n) (u₀.power flag n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show p.Valid σ 1 (.lit 1) by simpa only [Nat.cast_one] using p.valid_lit σ 1)
  | succ j ih => rw [pow_succ'];exact u.mul ih d

theorem Mode.evaluate (d : p.Mode σ flag lo hi) (r : Remaining) (f : ℕ → Cell)
    (valid : ∀ i, p.Valid σ (readW0q h r (coord i)) (f i)) (u : Expr68) :
    p.Valid σ (source h r u) (Cell.expand f flag u) := by
  induction u with
  | atom j => exact valid j
  | lit n => exact valid_lit p σ n
  | neg _ ih => exact ih.neg
  | mul _ _ eh eg => exact eh.mul eg d
  | add _ _ eh eg => exact eh.add eg
  | pow _ n ih => exact ih.power d n

theorem Valid.high (u : p.Valid σ x u₀) (v : p.read x=0) : Correct σ 0 u₀.high := by
  obtain ⟨_,_,_,_,j,_,_,_,w⟩ := u
  rw [←j.high,v] at w
  exact w

end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
