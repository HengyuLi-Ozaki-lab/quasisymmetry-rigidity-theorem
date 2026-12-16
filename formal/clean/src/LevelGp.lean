import SourceGp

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

theorem dot_l (x : Vec ℝ) : dot 0 x=0 := by simp [dot]
theorem dot_r (x : Vec ℝ) : dot x 0=0 := by simp [dot]
theorem cross_l (x : Vec ℝ) : cross 0 x=0 := by simp [cross]
theorem cross_r (x : Vec ℝ) : cross x 0=0 := by simp [cross]

noncomputable def rad (t : Tape (m.params r) l) := conv (·*·) t.U t.R
noncomputable def lon (t : Tape (m.params r) l) := conv (·*·) t.U (strengthPair (m.params r))

include rec

theorem solvedT (s : m.interval) (n j : ℕ) (hn : 0<n) :
    (F s n j).1 = (rad t n j - middle dot (src t F V s) (radial (F s)) n j) / n := by
  have pv : conv dot (src t F V s) (radial (F s)) n j=rad t n j :=
    congrFun (congrFun (rec.raw s).rad n) j
  rw [crossbar dot dot_l dot_r hn (src_out rec s)
    (fun i _ => by simp [radial,scale]),src0 rec,
    show radial (F s) 0 0=0 by simp [radial,scale],dot_r,add_zero] at pv
  rw [←pv,add_sub_cancel_left]
  have ne : (n:ℝ) ≠ 0 := by positivity
  simp [dot,eT,radial,scale,mul_div_cancel_left₀ _ ne,ne]

theorem solvedU (s : m.interval) (n j : ℕ) (hn : 0<n) (hn' : n≤5) :
    (F s n j).2.1 = ((base t V s n j).1 + 2*(m.params r).D (fun a => (F a n j).1) s +
      (jterm (m.params r) (F s) n j).1 + middle dot (src t F V s) (V s) n j - lon t n j) /
          (2*(m.params r).k s) := by
  have pv : conv dot (src t F V s) (V s) n j=lon t n j := (rec.raw s).pair n hn' j
  rw [crossbar dot dot_l dot_r hn (src_out rec s) (fun i z => rec.outV s 0 i (Nat.pos_of_ne_zero z)),
    src0 rec,vel0 rec,num rec s n j hn] at pv
  have ve : (V s n j).1=(m.params r).D (fun a => (F a n j).1) s-(m.params r).k s*(F s n j).2.1 := by
    rw [rec.vel,arc,if_neg hn.ne']
  rw [←pv]
  simp only [dot,eT,Prod.fst_add,Prod.snd_add,zero_mul,mul_zero,mul_one,one_mul,add_zero,ve]
  apply (eq_div_iff (mul_ne_zero two_ne_zero (m.k_pos r s).ne')).mpr
  ring

theorem dx0 (s : m.interval) :
    dX (F s) 0 0=(0,1/(m.params r).k s,(m.params r).k s*(m.params r).S s) := by
  simp [dX,rec.left,scale]
theorem dy0 (s : m.interval) : dY (F s) 0 0=(0,0,(m.params r).k s) := by
  simp [dY,rec.right,scale]
theorem dx_out (s : m.interval) (j : ℕ) (hj : j≠0) : dX (F s) 0 j=0 := by
  by_cases h : j=1
  · simp [dX,h,scale]
  simp [dX,rec.outF s 1 j (by omega),scale]
theorem dy_out (s : m.interval) (j : ℕ) (hj : j≠0) : dY (F s) 0 j=0 := by
  simp [dY,rec.outF s 1 (j+1) (by omega),scale]

theorem quad0 (s : m.interval) : quad F s 0 0=eT := by
  simp [quad,conv,dx0 rec,dy0 rec,cross,eT,(m.k_pos r s).ne']
theorem quad_out (s : m.interval) (j : ℕ) (hj : j≠0) : quad F s 0 j=0 := by
  simp only [quad,conv,Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i=0
  · subst i
    rw [Nat.sub_zero,dy_out rec _ _ hj,cross_r]
  rw [dx_out rec _ _ hi,cross_l]

end QSR.Integration.LiveSx.StepGp
