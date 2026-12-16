import Emit0al
import CurlGp

noncomputable section
namespace QSR.Integration.LiveSx.StepGp.Build
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable {Ω : Set V} {B₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets}
variable (rec : Record m r t α F V Z)
variable (t α F V Z) (s : m.interval)

theorem rlit (n : ℕ) : Expr.read (.lit n) t α F V Z s = n := rfl
theorem rinv (n : ℕ) : Expr.read (.invN n) t α F V Z s = (n:ℝ)⁻¹ := rfl
theorem rplus (a b : Expr) : Expr.read (a.plus b) t α F V Z s=Expr.read a t α F V Z s+Expr.read b t α F V Z s := rfl
theorem rmul (a b : Expr) : Expr.read (a.mul b) t α F V Z s=Expr.read a t α F V Z s*Expr.read b t α F V Z s := rfl
theorem rsub (a b : Expr) : Expr.read (sub a b) t α F V Z s=Expr.read a t α F V Z s-Expr.read b t α F V Z s := by
  change Expr.read a t α F V Z s + -Expr.read b t α F V Z s = Expr.read a t α F V Z s-Expr.read b t α F V Z s
  rw [sub_eq_add_neg]
theorem rref (q : Slot) : Expr.read (.ref q) t α F V Z s=q.val t α F V Z s := rfl
theorem rrate (q : Slot) : Expr.read (.rate q) t α F V Z s=(m.params r).D (q.val t α F V Z) s := rfl

theorem total (f : ℕ → Expr) (n : ℕ) :
    Expr.read (sum f n) t α F V Z s = ∑ h ∈ Finset.range n, Expr.read (f h) t α F V Z s := by
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty,show sum f 0=.lit 0 from rfl,rlit,Nat.cast_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ,←ih]
    rfl

noncomputable def take (i : ℕ) : Vec ℝ →+ ℝ where
  toFun x := comp x i
  map_zero' := by rcases i with _|_|_ <;> rfl
  map_add' := by intro x y;rcases i with _|_|_ <;> rfl

theorem take_val (i : ℕ) (v : Vec ℝ) : take i v=comp v i := rfl
theorem take_zero (i : ℕ) : comp 0 i=0 := map_zero (take i)
theorem take_add (i : ℕ) (v w : Vec ℝ) : comp (v+w) i=comp v i+comp w i := map_add (take i) v w
theorem take_sub (i : ℕ) (v w : Vec ℝ) : comp (v-w) i=comp v i-comp w i := map_sub (take i) v w
theorem take_scale (i : ℕ) (x : ℝ) (v : Vec ℝ) : comp (scale x v) i=x*comp v i := by
  rcases i with _|_|_ <;> rfl
theorem unit_read (i : ℕ) : Expr.read (one i) t α F V Z s=comp eT i := by
  rcases i with _|_|_ <;> simp [one,rlit,comp,eT]

variable {A B C X Y : Type} [AddCommGroup C]
theorem full_conv (φ : C →+ ℝ) (a : A → B → C) (x : Series A) (y : Series B)
    (f : X → Y → Expr) (u : ℕ → ℕ → X) (v : ℕ → ℕ → Y) (n j : ℕ)
    (ev : ∀ h k, Expr.read (f (u h k) (v (n-h) (j-k))) t α F V Z s=φ (a (x h k) (y (n-h) (j-k)))) :
    Expr.read (convS f u v false n j) t α F V Z s = φ (conv a x y n j) := by
  rw [convS,total,conv,map_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [if_neg (by simp),total,map_sum]
  exact Finset.sum_congr rfl (fun k _ => ev h k)

theorem middle_conv [Zero A] [Zero B] (φ : C →+ ℝ) (a : A → B → C)
    (left : ∀ b, a 0 b=0) (right : ∀ a₀, a a₀ 0=0)
    (x : Series A) (y : Series B)
    (f : X → Y → Expr) (u : ℕ → ℕ → X) (v : ℕ → ℕ → Y) (n j : ℕ)
    (ev : ∀ h k, h<n → n-h<n →
      Expr.read (f (u h k) (v (n-h) (j-k))) t α F V Z s=φ (a (x h k) (y (n-h) (j-k)))) :
    Expr.read (convS f u v true n j) t α F V Z s = φ (middle a x y n j) := by
  rw [convS,total,middle,conv,map_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases active : h<n ∧ n-h<n
  · rw [if_neg (by tauto),total,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [crop,if_pos active.1,crop,if_pos active.2]
    exact ev h k active.1 active.2
  rw [if_pos ⟨rfl,active⟩,rlit,Nat.cast_zero,←map_zero φ]
  congr 1
  symm
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : h<n
  · rw [show crop y n (n-h) (j-k)=0 by rw [crop,if_neg (fun z => active ⟨h1,z⟩)],right]
  rw [crop,if_neg h1,left]

end QSR.Integration.LiveSx.StepGp.Build
