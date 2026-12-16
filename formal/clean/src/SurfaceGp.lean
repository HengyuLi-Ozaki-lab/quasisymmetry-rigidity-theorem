import LevelGp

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
noncomputable def areaMid (F : m.interval → Jets) (s : m.interval) (n j : ℕ) : ℝ :=
  (middle cross (dX (F s)) (dY (F s)) (n-1) j).1

noncomputable def corner {V : m.interval → Jets} (F : m.interval → Jets) (s : m.interval) (n j : ℕ) : ℝ :=
  middle dot (V s) (quad F s) (n-1) j + (V s (n-1) j).1 + areaMid F s n j

include rec
theorem solvedV (s : m.interval) (n j : ℕ) (hn : 2≤n) :
    (F s n (j+1)).2.2 =
      (m.params r).k s / ((j:ℝ)+1) *
      (t.U (n-1) j - corner (V:=V) F s n j -
        (m.params r).k s * (((n:ℝ)-j)*(F s n j).2.1 -
          (m.params r).S s*((j:ℝ)+1)*(F s n (j+1)).2.1)) := by
  have pos : 0<n-1 := by omega
  have eq : conv dot (V s) (quad F s) (n-1) j=t.U (n-1) j :=
    congrFun (congrFun (rec.raw s).vol (n-1)) j
  rw [crossbar dot dot_l dot_r pos (fun i z => rec.outV _ 0 i (Nat.pos_of_ne_zero z))
    (quad_out rec s),quad0 rec,vel0 rec] at eq
  have q : quad F s (n-1) j=middle cross (dX (F s)) (dY (F s)) (n-1) j +
      cross (dX (F s) (n-1) j) (dY (F s) 0 0) +
      cross (dX (F s) 0 0) (dY (F s) (n-1) j) :=
    crossbar cross cross_l cross_r pos (dx_out rec s) (dy_out rec s) _
  rw [dx0 rec,dy0 rec,dX,dY,Nat.sub_add_cancel (show 1≤n by omega),
    Nat.cast_sub (show 1≤n by omega),Nat.cast_one,sub_add_cancel] at q
  rw [q] at eq
  rw [←eq,corner,areaMid]
  simp only [dot,cross,scale,eT,Prod.fst_add,Prod.snd_add,
    zero_mul,mul_zero,mul_one,one_mul,zero_add,add_zero]
  have nk := (m.k_pos r s).ne'
  field_simp
  ring

end QSR.Integration.LiveSx.StepGp
