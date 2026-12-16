import Cartesian32
import Transfer32
import Top32

/-! Two cubic tests expressed either in ordinary Cartesian coordinates or
in polar variables. W is a filtration on the elements of the same field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option maxHeartbeats 1000000
variable {F : Type*} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem turn_test (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell)) :
    f.W 2 (d (d (f.x*d f.y - f.y*d f.x))) ↔
    f.W 2 (d f.ell + 2*f.s*f.ell/f.N) := by
  have i0 : ii F ≠ 0 := (map_ne_zero (algebraMap ℂ F)).mpr Complex.I_ne_zero
  rw [← f.scale_lower (ii_mem _) i0, ← f.scale_lower f.Nz_mem.1 f.N_ne
    (p:=d f.ell + 2*f.s*f.ell/f.N)]
  apply f.shift_lower
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  rw [f.area_identity,mul_add f.N (d f.ell),mul_div_cancel₀ _ f.N_ne]
  rw [sub_right_comm,add_sub_cancel_left]
  exact (W.turn.mul ds).sub ((ds.rate ds dl).div two)

theorem dot_test (ds : f.W 1 (d f.s)) {Q c : F} (hc : c ∈ layer d k j 1) :
    f.W 2 (Q-c*(d f.x*d (d f.x)+d f.y*d (d f.y))) ↔
    f.W 2 (Q+c*f.polarT) := by
  apply f.shift_lower
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have eq : Q-c*(d f.x*d (d f.x)+d f.y*d (d f.y)) - (Q+c*f.polarT) = -(c*(f.m*d f.s/2)) := by
    rw [← f.dot_identity,polarT]
    ring
  rw [eq]
  exact (W.left hc ((W.turn.mul ds).div two)).neg

theorem polar_drop (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell))
    {Q c : F} (hc : c ∈ layer d k j 0) (hn : c ≠ 0) (dq : f.W 3 (d Q))
    (ang : f.W 2 (d f.ell + 2*f.s*f.ell/f.N))
    (low : f.W 2 (Q+c*f.polarT)) : f.TopDrop := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have wt : f.W 3 f.polarT := by
    unfold polarT
    rw [sq]
    exact ((W.left f.Nz_mem.1 W.turn).mul W.jerk).add
      ((W.rad.mul ((W.turn.mul W.turn).sub W.jerk)).div two)
  exact f.drop_of_primitive ds ang (f.recover_derivative ds dl hc hn dq wt low)

end QSR.Integration.Ord.AxisField.Fiber
