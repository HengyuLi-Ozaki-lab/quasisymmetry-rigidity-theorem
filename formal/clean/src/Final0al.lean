import Solve0al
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
variable (s : m.interval)

include rec
theorem read_fpos (n j i : ℕ) (hq : (Slot.pos n j i).Active) :
    Expr.read (fpos n j i) t α F V Z s=comp (F s n j) i := by
  change 2≤n ∧ n≤5 ∧ j≤n ∧ i≤2 at hq
  obtain ⟨hn,hu,hj,hi⟩ := hq
  rw [fpos]
  by_cases l : i=0
  · subst i;rw [if_pos rfl,read_t rec s n j hn hu];rfl
  rw [if_neg l]
  by_cases r : i=1
  · subst i;rw [if_pos rfl,read_u rec s n j hn hu hj];rfl
  rw [if_neg r]
  have eq : i=2 := by omega
  subst i
  rcases j with _|j
  · rw [if_pos rfl,read_h rec s n hn hu];rfl
  rw [if_neg (by omega),Nat.add_sub_cancel,read_v rec s n j hn hu]
  rfl

theorem read_arc (n j i : ℕ) (hq : (Slot.vel n j i).Active) :
    Expr.read (arc n j i) t α F V Z s=comp (V s n j) i := by
  change 1≤n ∧ n≤5 ∧ j≤n ∧ i≤2 at hq
  obtain ⟨hn,_,_,hi⟩ := hq
  rw [rec.vel s,Gauged.arc,if_neg (by omega)]
  interval_cases i <;>
    simp only [arc,show ¬((1:ℕ)=0) from by decide,show ¬((2:ℕ)=0) from by decide,
      show ¬((2:ℕ)=1) from by decide,if_neg,if_true,if_false,rsub,rplus,rmul,read_position rec] <;> rfl

theorem read_src (n j i : ℕ) (hq : (Slot.num n j i).Active) :
    Expr.read (src n j i) t α F V Z s=comp (StepGp.src t F V s n j) i := by
  change 1≤n ∧ n≤5 ∧ j≤n ∧ i≤2 at hq
  obtain ⟨hn,hu,hj,_⟩ := hq
  rw [src,rplus,rplus,read_base rec s _ _ _ hu hj,read_velocity rec,read_current rec,
    num rec s n j hn,take_add,take_add]

theorem read_mag (n j i : ℕ) (hq : (Slot.mag n j i).Active) :
    Expr.read (mag n j i) t α F V Z s=comp (Z s n j) i := by
  change 1≤n ∧ n≤5 ∧ j≤n ∧ i≤2 at hq
  obtain ⟨hn,hu,hj,_⟩ := hq
  rw [mag,rsub,read_numerator rec s _ _ _ (.inr hj),read_mass_top rec s _ _ _ hu hj,
    StepGp.mag rec s n j hn,take_sub]

end QSR.Integration.LiveSx.StepGp.Build
namespace QSR.Integration.LiveSx.StepGp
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
include rec
theorem emit_val (q : Slot) (hq : q.Active) :
    q.val t α F V Z=(emit q).read t α F V Z := by
  funext s
  cases q with
  | pos n j i => exact (Build.read_fpos rec s n j i hq).symm
  | vel n j i => exact (Build.read_arc rec s n j i hq).symm
  | num n j i => exact (Build.read_src rec s n j i hq).symm
  | mag n j i => exact (Build.read_mag rec s n j i hq).symm
  | area n j i => exact (Build.read_area rec s n j i).symm
  | _ => exact False.elim hq

theorem curl_val (n j : ℕ) (hn : 2≤n) (hu : n≤5) (hj : j<n) :
    (curl n j).read t α F V Z=0 := by
  funext s
  exact Build.read_curl rec s n j hn hu hj

end QSR.Integration.LiveSx.StepGp
