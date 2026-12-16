import SurfaceGp

noncomputable section
namespace QSR.Integration.LiveSx.StepGp
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor 
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
variable {Ω : Set V} {B₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets}
variable (rec : Record m r t α F V Z)

inductive Slot
| k | ik | kS | tau | a | b | ia
| mass (n j : ℕ)
| flux (n j : ℕ)
| radial (n j : ℕ)
| longitudinal (n j : ℕ)
| rot (n j : ℕ)
| pos (n j i : ℕ)
| vel (n j i : ℕ)
| num (n j i : ℕ)
| mag (n j i : ℕ)
| area (n j i : ℕ)


inductive Expr
| ref (q : Slot)
| rate (q : Slot)
| lit (n : ℕ)
| invN (n : ℕ)
| plus (x y : Expr)
| mul (x y : Expr)
| neg (x : Expr)

noncomputable def comp (v : Vec ℝ) (n : ℕ) : ℝ :=
  if n=0 then v.1 else if n=1 then v.2.1 else v.2.2

noncomputable def Slot.val (q : Slot) (t : Tape (m.params r) l) (α : ℝ) (F V Z : m.interval → Jets)
    (s : m.interval) : ℝ :=
  @Slot.rec (fun _ => ℝ)
    ((m.params r).k s) (((m.params r).k s)⁻¹) ((m.params r).k s*(m.params r).S s)
    ((m.params r).τ s) m.a m.b m.a⁻¹ t.U t.W (rad t) (lon t) (target t α)
    (fun n j => comp (F s n j)) (fun n j => comp (V s n j))
    (fun n j => comp (src t F V s n j)) (fun n j => comp (Z s n j))
    (fun n j => comp (quad F s n j)) q

noncomputable def Slot.Active : Slot → Prop :=
  let act := fun n j i => 1≤n ∧ n≤5 ∧ j≤n ∧ i≤2
  @Slot.rec (fun _ => Prop) False False False False False False False
    (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
    (fun _ _ => False) (fun _ _ => False)
    (fun n j i => 2≤n ∧ n≤5 ∧ j≤n ∧ i≤2) act act act
    (fun n j i => 1≤n ∧ n≤3 ∧ j≤n ∧ i≤2)

noncomputable def Expr.read (e : Expr) (t : Tape (m.params r) l) (α : ℝ)
    (F V Z : m.interval → Jets) : m.interval → ℝ :=
  @Expr.rec (fun _ => m.interval → ℝ)
    (fun q => q.val t α F V Z)
    (fun q => (m.params r).D (q.val t α F V Z))
    (fun n _ => (n:ℝ)) (fun n _ => (n:ℝ)⁻¹)
    (fun _ _ x y => x+y) (fun _ _ x y => x*y) (fun _ x => -x) e

end QSR.Integration.LiveSx.StepGp
