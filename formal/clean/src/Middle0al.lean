import Vector0al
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

theorem read_midDot {x y : FieldV} {u v : Jets} (n j : ℕ)
    (hx : ∀ h k i, h<n → Expr.read (x h k i) t α F V Z s=comp (u h k) i)
    (hy : ∀ h k i, h<n → Expr.read (y h k i) t α F V Z s=comp (v h k) i) :
    Expr.read (midDot x y n j) t α F V Z s=middle Gauged.dot u v n j := by
  apply middle_conv t α F V Z s (AddMonoidHom.id ℝ) Gauged.dot dot_l dot_r u v dot x y n j
  intro h k l r
  exact read_dot s (fun i => hx h k i l) (fun i => hy _ _ i r)

theorem read_scaling {q : ℕ → ℕ → Slot} {c : Series ℝ}
    {x : FieldV} {v : Jets} (n j i : ℕ)
    (hq : ∀ h k, h<n → Expr.read (scalar q h k) t α F V Z s=c h k)
    (hx : ∀ h k i, Expr.read (x h k i) t α F V Z s=comp (v h k) i) :
    Expr.read (scaling q x n j i) t α F V Z s=comp (middle scale c v n j) i := by
  apply middle_conv t α F V Z s (take i) scale (fun _ => by simp [scale])
    (fun _ => by simp [scale]) c v (sc i) (scalar q) x n j
  intro h k l _
  exact read_sc s i (hq h k l) (hx _ _)

theorem read_lower {q : ℕ → ℕ → Slot} {c : Series ℝ}
    {x : FieldV} {v : Jets} (n j i : ℕ)
    (hq : ∀ h k, h<n → Expr.read (scalar q h k) t α F V Z s=c h k)
    (hx : ∀ h k i, Expr.read (x h k i) t α F V Z s=comp (v h k) i)
    (top : Expr.read (scalar q n j) t α F V Z s=c n j) :
    Expr.read (lower q x n j i) t α F V Z s=comp (middle scale c v n j+scale (c n j) eT) i := by
  rw [lower,rplus,rmul,read_scaling s n j i hq hx,top,unit_read,take_add,take_scale]

include rec
theorem read_base (n j i : ℕ) (hn : n≤5) (hj : j≤n) :
    Expr.read (lower Slot.flux velocity n j i) t α F V Z s=comp (base t V s n j) i :=
  read_lower s n j i (fun h k l => read_flux s h k (.inl (by omega)))
    (read_velocity rec s) (read_flux s n j (.inr hj))

theorem read_mass_mid (n j i : ℕ) (hn : n≤5) :
    Expr.read (scaling Slot.mass magnetic n j i) t α F V Z s=comp (middle scale t.U (Z s) n j) i :=
  read_scaling s n j i (fun h k l => read_mass s h k (.inl (by omega))) (read_magnetic rec s)

theorem read_mass_top (n j i : ℕ) (hn : n≤5) (hj : j≤n) :
    Expr.read (lower Slot.mass magnetic n j i) t α F V Z s=
      comp (middle scale t.U (Z s) n j+scale (t.U n j) eT) i :=
  read_lower s n j i (fun h k l => read_mass s h k (.inl (by omega)))
    (read_magnetic rec s) (read_mass s n j (.inr hj))

theorem read_area (n j i : ℕ) :
    Expr.read (area n j i) t α F V Z s=comp (quad F s n j) i := by
  apply full_conv t α F V Z s (take i) Gauged.cross (dX (F s)) (dY (F s)) (cross i)
    (dx position) (dy position) n j
  intro h k
  exact read_cross s i (read_dx s (read_position rec s) (rec.outF s) h k)
    (read_dy s (read_position rec s) _ _)

theorem read_areaMid (n j : ℕ) :
    Expr.read (convS (cross 0) (dx position) (dy position) true (n-1) j) t α F V Z s=areaMid F s n j := by
  apply middle_conv t α F V Z s (take 0) Gauged.cross cross_l cross_r (dX (F s)) (dY (F s)) (cross 0)
    (dx position) (dy position) (n-1) j
  intro h k _ _
  exact read_cross s 0 (read_dx s (read_position rec s) (rec.outF s) h k)
    (read_dy s (read_position rec s) _ _)

theorem read_corner (n j : ℕ) :
    Expr.read (corner n j) t α F V Z s=StepGp.corner (V:=V) F s n j := by
  have q := read_midDot s (n-1) j (fun h k i _ => read_velocity rec s h k i)
    (fun h k i _ => read_surface rec s h k i)
  rw [corner,rplus,rplus,q,read_velocity rec,read_areaMid rec]
  rfl

end QSR.Integration.LiveSx.StepGp.Build
