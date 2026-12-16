import FrameGq
noncomputable section
namespace QSR.Integration.LiveSx.StepGp
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Ticket := ℕ × ℕ × ℕ × ℕ
noncomputable def key : Slot → Ticket :=
  @Slot.rec (fun _ => Ticket)
    (0,0,0,0) (1,0,0,0) (2,0,0,0) (3,0,0,0) (4,0,0,0) (5,0,0,0) (6,0,0,0)
    (fun n j => (7,n,j,0)) (fun n j => (8,n,j,0)) (fun n j => (9,n,j,0))
    (fun n j => (10,n,j,0)) (fun n j => (11,n,j,0))
    (fun n j i => (12,n,j,i)) (fun n j i => (13,n,j,i))
    (fun n j i => (14,n,j,i)) (fun n j i => (15,n,j,i))
    (fun n j i => (16,n,j,i))

noncomputable def unravel (t : Ticket) : Slot :=
  let q := t.1
  let n := t.2.1
  let j := t.2.2.1
  let i := t.2.2.2
  if q=0 then .k else if q=1 then .ik else if q=2 then .kS else
  if q=3 then .tau else if q=4 then .a else if q=5 then .b else if q=6 then .ia else
  if q=7 then .mass n j else if q=8 then .flux n j else if q=9 then .radial n j else
  if q=10 then .longitudinal n j else if q=11 then .rot n j else
  if q=12 then .pos n j i else if q=13 then .vel n j i else
  if q=14 then .num n j i else if q=15 then .mag n j i else .area n j i
theorem unravel_key (s : Slot) : unravel (key s)=s := by cases s <;> rfl
theorem key_eq {s t : Slot} (e : (key s == key t)=true) : s=t := by
  simpa only [unravel_key] using congrArg unravel (eq_of_beq e)

structure Node where
  slot : Slot
  frame : Rings.Frame

noncomputable def lookup (s : Slot) (d : Bool) : List Node → Rings.Spot :=
  @List.rec Node (fun _ => Rings.Spot) .hide (fun a _ y =>
    if key s == key a.slot then if d then a.frame.rate else a.frame.top else y)

noncomputable def run (q : List Node) : Expr → Rings.Spot :=
  @Expr.rec (fun _ => Rings.Spot)
    (fun s => lookup s false q) (fun s => lookup s true q) Rings.Spot.lit Rings.Spot.invN
    (fun _ _ x y => x.add y) (fun _ _ x y => x.mul y) (fun _ x => x.neg)

structure Job where
  Ω : Set V
  B : Target.Field
  Ψ : Scalar
  m : Mark Ω B Ψ
  r : Remaining
  l : Fin 5 → ℝ
  t : Tape (m.params r) l
  α : ℝ
  F : m.interval → Jets
  V : m.interval → Jets
  Z : m.interval → Jets
  input : Record m r t α F V Z
  C : ℝ
  g : Rings m r C
  σ : ℕ → ℝ
  b : σ 4=m.b

namespace Job
variable (h : Job)
def Has (a : Node) := h.g.Hold h.σ (a.slot.val h.t h.α h.F h.V h.Z) a.frame
def All (v : List Node) := ∀ x∈v, h.Has x

theorem empty : h.All [] := by intro x e;cases e
theorem cons {a : Node} {v : List Node} (d : h.Has a) (f : h.All v) : h.All (a::v) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|u
  · exact d
  exact f _ u

theorem find {v : List Node} (f : h.All v) (s : Slot) (d : Bool) :
    h.g.Tracks h.σ (if d then (h.m.params h.r).D (s.val h.t h.α h.F h.V h.Z)
      else s.val h.t h.α h.F h.V h.Z) (lookup s d v) := by
  induction v with
  | nil => exact Rings.Tracks.hide _
  | cons a v ih =>
    change h.g.Tracks _ _ (if key s == key a.slot then if d then a.frame.rate
      else a.frame.top else lookup s d v)
    by_cases e : (key s == key a.slot)=true
    · rw [if_pos e]
      rw [key_eq e]
      have y := f a List.mem_cons_self
      cases d
      · exact Rings.Hold.top y
      exact Rings.Hold.rate y
    rw [if_neg e]
    exact ih (fun x u => f x (List.mem_cons_of_mem _ u))

theorem calc_read {v : List Node} (f : h.All v) (e : Expr) :
    h.g.Tracks h.σ (e.read h.t h.α h.F h.V h.Z) (run v e) := by
  induction e with
  | ref s => exact h.find f s false
  | rate s => exact h.find f s true
  | lit n => exact Rings.Tracks.lit _ n
  | invN n => exact Rings.Tracks.invN _ n
  | plus x y i j => exact i.add j
  | mul x y i j => exact i.mul j
  | neg x i => exact i.neg

theorem add_node {v : List Node} (f : h.All v) {q : Node} (e : Expr) (d : Data)
    (eq : q.slot.val h.t h.α h.F h.V h.Z=e.read h.t h.α h.F h.V h.Z)
    (c : q.frame.check (run v e) d=true) : h.Has q := by
  unfold Has
  rw [eq]
  exact Rings.Hold.of_check h.b (h.calc_read f e) c

theorem last {v : List Node} (f : h.All v) {q : Rings.Frame} (e : Expr) (d : Data)
    (eq : e.read h.t h.α h.F h.V h.Z=0)
    (c : q.check (run v e) d=true) : h.g.Hold h.σ 0 q := by
  rw [←eq]
  exact Rings.Hold.of_check h.b (h.calc_read f e) c
end Job
end QSR.Integration.LiveSx.StepGp
