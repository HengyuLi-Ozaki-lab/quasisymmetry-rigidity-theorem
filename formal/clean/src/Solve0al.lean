import Middle0al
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
theorem read_edge (n j : ℕ) :
    Expr.read (edge n j) t α F V Z s=StepGp.edge F Z s n j := by
  have a := read_midDot s (n-1) j
    (fun h k i _ => read_dx s (read_magnetic rec s) (rec.outZ s) h k i)
    (fun h k i _ => read_dy s (read_position rec s) h k i)
  have b := read_midDot s (n-1) j
    (fun h k i _ => read_dy s (read_magnetic rec s) h k i)
    (fun h k i _ => read_dx s (read_position rec s) (rec.outF s) h k i)
  rw [edge,rsub,a,b]
  rfl

theorem read_rim (n j : ℕ) :
    Expr.read (rim n j) t α F V Z s=StepGp.rim F Z s n j ((m.params r).k s) ((m.params r).k s*(m.params r).S s) := by
  have u := read_dot s (read_magnetic rec s 1 1) (read_position rec s n j)
  have v := read_dot s (read_magnetic rec s 1 0) (read_position rec s n (j+1))
  simp only [rim,rplus,rsub,rmul,read_edge rec,rlit,Nat.cast_add,Nat.cast_one,u,v,read_magnetic rec]
  rw [StepGp.rim,div_eq_mul_inv]
  rfl

theorem read_shifted (n : ℕ) (hn : 2≤n) (hu : n≤5) :
    Expr.read (shifted n) t α F V Z s=StepGp.shifted t F V Z s n := by
  simp only [shifted,rsub,rplus,rmul,rlit,Nat.cast_ofNat,
    read_base rec s n 1 2 hu (by omega),read_velocity rec,read_position rec,read_mass_mid rec s n 1 2 hu]
  rfl

theorem read_curl (n j : ℕ) (hn : 2≤n) (hu : n≤5) (hj : j<n) :
    Expr.read (curl n j) t α F V Z s=0 := by
  simp only [curl,rsub,rplus,rmul,rlit,read_rim rec,read_magnetic rec]
  exact row rec s n j hn hu hj

theorem read_t (n j : ℕ) (hn : 2≤n) (hu : n≤5) :
    Expr.read (solveT n j) t α F V Z s=(F s n j).1 := by
  have g := read_midDot s n j (fun h k i l => read_numerator rec s h k i (.inl (by omega)))
    (fun h k i _ => read_stretch rec s h k i)
  rw [solveT,rmul,rsub,g,rinv,solvedT rec s n j (by omega),div_eq_mul_inv]
  rfl

theorem read_u (n j : ℕ) (hn : 2≤n) (hu : n≤5) (hj : j≤n) :
    Expr.read (solveU n j) t α F V Z s=(F s n j).2.1 := by
  have g := read_midDot s n j (fun h k i l => read_numerator rec s h k i (.inl (by omega)))
    (fun h k i _ => read_velocity rec s h k i)
  simp only [solveU,rmul,rsub,rplus,rlit,rinv,Nat.cast_ofNat,read_base rec s n j 0 hu hj,read_current rec,g]
  rw [solvedU rec s n j (by omega) hu,div_eq_mul_inv,mul_inv_rev,mul_comm ((m.params r).k s)⁻¹,←mul_assoc]
  rfl

theorem read_v (n j : ℕ) (hn : 2≤n) (hu : n≤5) :
    Expr.read (solveV n j) t α F V Z s=(F s n (j+1)).2.2 := by
  simp only [solveV,rmul,rsub,rlit,rinv,Nat.cast_add,Nat.cast_one,read_corner rec,
    read_mass s (n-1) j (.inl (by omega)),read_position rec]
  rw [solvedV rec s n j hn,div_eq_mul_inv,mul_sub ((m.params r).k s)]
  simp only [show Expr.read (.ref .kS) t α F V Z s=(m.params r).k s*(m.params r).S s from rfl,mul_assoc]
  rfl

theorem read_h (n : ℕ) (hn : 2≤n) (hu : n≤5) :
    Expr.read (solveH n) t α F V Z s=(F s n 0).2.2 := by
  simp only [solveH,rmul,rsub,rplus,rlit,rinv,Nat.cast_sub (show 1≤n by omega),
    Nat.cast_one,read_rim rec,read_shifted rec s n hn hu]
  rw [solvedH rec s n hn hu]
  simp only [div_eq_mul_inv,mul_inv_rev,
    show Expr.read (.ref .k) t α F V Z s=(m.params r).k s from rfl,
    show Expr.read (.ref .ik) t α F V Z s=((m.params r).k s)⁻¹ from rfl,
    show Expr.read (.ref .ia) t α F V Z s=m.a⁻¹ from rfl,
    show Expr.read (.ref (.rot n 1)) t α F V Z s=target t α n 1 from rfl]
  ring

end QSR.Integration.LiveSx.StepGp.Build
