import Access0al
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

theorem read_dot {x y : EV} {u v : Vec ℝ}
    (hx : ∀ i, Expr.read (x i) t α F V Z s=comp u i) (hy : ∀ i, Expr.read (y i) t α F V Z s=comp v i) :
    Expr.read (dot x y) t α F V Z s=Gauged.dot u v := by
  simp only [dot,rplus,rmul,hx,hy]
  rfl

theorem read_cross {x y : EV} {u v : Vec ℝ} (i : ℕ)
    (hx : ∀ j, Expr.read (x j) t α F V Z s=comp u j) (hy : ∀ j, Expr.read (y j) t α F V Z s=comp v j) :
    Expr.read (cross i x y) t α F V Z s=comp (Gauged.cross u v) i := by
  rcases i with _|_|_ <;>
    simp [cross,rsub,rmul,hx,hy,comp,Gauged.cross]

theorem read_sc {e : Expr} {x : EV} {v : Vec ℝ} {c : ℝ} (i : ℕ)
    (he : Expr.read e t α F V Z s=c) (hx : ∀ j, Expr.read (x j) t α F V Z s=comp v j) :
    Expr.read (sc i e x) t α F V Z s=comp (scale c v) i := by
  rw [sc,rmul,he,hx,take_scale]

theorem read_dx {x : FieldV} {v : Jets}
    (hx : ∀ n j i, Expr.read (x n j i) t α F V Z s=comp (v n j) i)
    (out : ∀ n j, n<j → v n j=0) (n j i : ℕ) :
    Expr.read (dx x n j i) t α F V Z s=comp (dX v n j) i := by
  rw [dx,dX,take_scale]
  split
  · rw [rmul,rsub,rlit,rlit,hx,Nat.cast_add,Nat.cast_one]
  rw [rlit,Nat.cast_zero]
  by_cases h : j=n+1
  · subst j;simp
  rw [out _ _ (by omega),take_zero,mul_zero]

theorem read_dy {x : FieldV} {v : Jets}
    (hx : ∀ n j i, Expr.read (x n j i) t α F V Z s=comp (v n j) i) (n j i : ℕ) :
    Expr.read (dy x n j i) t α F V Z s=comp (dY v n j) i := by
  rw [dy,dY,take_scale,rmul,rlit,hx,Nat.cast_add,Nat.cast_one]

include rec
theorem read_stretch (n j i : ℕ) :
    Expr.read (stretch n j i) t α F V Z s=comp (radial (F s) n j) i := by
  rw [stretch,radial,rmul,rlit,read_position rec,take_scale]

theorem read_current (n j i : ℕ) :
    Expr.read (current n j i) t α F V Z s=comp (jterm (m.params r) (F s) n j) i := by
  rw [current,jterm,rsub,rmul,rmul,rlit,read_position rec,take_sub,take_scale]
  by_cases hj : j=0
  · rw [if_pos hj,if_pos hj,rlit,Nat.cast_zero,take_zero,Nat.cast_add,Nat.cast_one]
    rfl
  rw [if_neg hj,if_neg hj,rmul,rmul,rsub,rlit,rlit,read_position rec,take_scale]
  simp only [Nat.cast_add,Nat.cast_one]
  rfl

end QSR.Integration.LiveSx.StepGp.Build
