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

noncomputable def edge (F Z : m.interval → Jets) (s : m.interval) (n j : ℕ) : ℝ :=
  middle dot (dX (Z s)) (dY (F s)) (n-1) j - middle dot (dY (Z s)) (dX (F s)) (n-1) j
noncomputable def rim (F Z : m.interval → Jets) (s : m.interval) (n j : ℕ) (k sk : ℝ) : ℝ :=
  edge F Z s n j - ((n:ℝ)-j)*dot (Z s 1 1) (F s n j) +
   ((j:ℝ)+1)*(dot (Z s 1 0) (F s n (j+1)) -
      (Z s n (j+1)).2.1/k - sk*(Z s n (j+1)).2.2)

include rec

theorem zx0 (s : m.interval) : dX (Z s) 0 0=Z s 1 0 := by simp [dX,scale]
theorem zy0 (s : m.interval) : dY (Z s) 0 0=Z s 1 1 := by simp [dY,scale]
theorem zx_out (s : m.interval) (j : ℕ) (hj : j≠0) : dX (Z s) 0 j=0 := by
  by_cases h : j=1
  · simp [dX,h,scale]
  simp [dX,rec.outZ s 1 j (by omega),scale]
theorem zy_out (s : m.interval) (j : ℕ) (hj : j≠0) : dY (Z s) 0 j=0 := by
  simp [dY,rec.outZ s 1 (j+1) (by omega),scale]

theorem row (s : m.interval) (n j : ℕ) (hn : 2≤n) (hu : n≤5) (hj : j<n) :
    rim F Z s n j ((m.params r).k s) ((m.params r).k s*(m.params r).S s) +
      ((n:ℝ)-j)*(m.params r).k s*(Z s n j).2.2 - target t α n j = 0 := by
  have pos : 0<n-1 := by omega
  have e : conv dot (dX (Z s)) (dY (F s)) (n-1) j -
      conv dot (dY (Z s)) (dX (F s)) (n-1) j=target t α n j := by
    unfold target
    split
    · next h =>
      subst n
      exact (rec.raw s).rot j
    exact rec.rot s _ _ (by omega) (by omega) (by omega)
  rw [crossbar dot dot_l dot_r pos (zx_out rec s) (dy_out rec s),
    crossbar dot dot_l dot_r pos (zy_out rec s) (dx_out rec s),
    zx0 rec,zy0 rec,dx0 rec,dy0 rec] at e
  have xp (J : Jets) : dX J (n-1) j=scale ((n:ℝ)-j) (J n j) := by
    rw [dX,Nat.sub_add_cancel (show 1≤n by omega),Nat.cast_sub (show 1≤n by omega),
      Nat.cast_one,sub_add_cancel]
  have yp (J : Jets) : dY J (n-1) j=scale ((j:ℝ)+1) (J n (j+1)) := by
    rw [dY,Nat.sub_add_cancel (show 1≤n by omega)]
  rw [xp,xp,yp,yp] at e
  rw [←e,rim,edge]
  simp only [dot,scale]
  ring

noncomputable def shifted (t : Tape (m.params r) l) (F V Z : m.interval → Jets)
    (s : m.interval) (n : ℕ) : ℝ :=
  (base t V s n 1).2.2+(V s n 1).2.2+2*m.b*(F s n 2).2.2-
    (middle scale t.U (Z s) n 1).2.2

theorem solvedH (s : m.interval) (n : ℕ) (hn : 2≤n) (hu : n≤5) :
    (F s n 0).2.2 =
      (rim F Z s n 1 ((m.params r).k s) ((m.params r).k s*(m.params r).S s) +
      ((n:ℝ)-1)*(m.params r).k s*shifted t F V Z s n - target t α n 1) /
      (m.a*(m.params r).k s*n*((n:ℝ)-1)) := by
  have h := row rec s n 1 hn hu hn
  have bz : (Z s n 1).2.2=shifted t F V Z s n-m.a*n*(F s n 0).2.2 := by
    rw [mag rec s n 1 (by omega),num rec s n 1 (by omega),shifted]
    simp only [jterm,Prod.snd_add,Prod.snd_sub,scale,eT,Nat.cast_one,one_ne_zero,
      if_false,Nat.sub_self,add_sub_cancel_right,mul_zero,add_zero]
    change _ + (m.b * _ * _ - m.a * _ * _) - _ = _
    ring
  rw [bz,Nat.cast_one] at h
  have np : (1:ℝ)<n := by exact_mod_cast hn
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero m.a_ne
    (m.k_pos r s).ne') (by positivity)) (sub_ne_zero.mpr np.ne'))).mpr
  linear_combination -h

end QSR.Integration.LiveSx.StepGp
