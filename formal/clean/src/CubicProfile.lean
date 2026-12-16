import CubicSeparate
import CubicSolve

/-! Six substitutions forced by the two normalized third-order Laurent expansions.
This is an equivalence for the explicit table. The derivation of these expansions
from the physical compatibility equations is a separate obligation. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Cubic
open QSR.Target QSR.LocalJet

variable (c M t : ℝ) (q : Params)

theorem pole (hc : c ≠ 0) :
    Xm1 c M t q = (4*c)*(q.p - pressure c M t) := by
  unfold Xm1 pressure
  field_simp
  ring

theorem second_pole : Xm2 c M t q = -t^2*Xm1 c M t q := by
  unfold Xm2 Xm1
  ring

theorem transverse :
    Y01 c M t q = (3/c^2)*(q.D - c^2*(q.B-3*q.b)) := by
  unfold Y01
  ring

theorem transverse_x : X01 c M t q = Y01 c M t q / c^2 := by
  unfold X01 Y01
  rw [div_div,← pow_add]

theorem solve_rows (hc : c ≠ 0) (hM : M ≠ 0) :
    ZeroRows c M t q ↔ Solved c M t q := by
  constructor
  · rintro ⟨y0,yv,y1,_,z,x0,_,x1⟩
    rw [pole c M t q hc] at z
    rw [transverse] at yv
    have hp := sub_eq_zero.mp <| (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) hc)
    have hD := sub_eq_zero.mp <| (mul_eq_zero.mp yv).resolve_left
      (div_ne_zero (by norm_num) (pow_ne_zero 2 hc))
    refine ⟨hp,hD,sub_eq_zero.mp ?_,sub_eq_zero.mp ?_,sub_eq_zero.mp ?_,sub_eq_zero.mp ?_⟩
    · simp only [recoverA c M t q hc hM hp,y0,y1,x0,x1,mul_zero,zero_add]
    · simp only [recoverC c M t q hc hM hp,y0,y1,x0,mul_zero,zero_add]
    · simp only [recovera c M t q hc hp,y1,x1,mul_zero,zero_add]
    · simp only [recovern c M t q hc hp,y0,y1,x0,mul_zero,zero_add]
  · intro h
    have z : Xm1 c M t q = 0 := by rw [pole c M t q hc,h.1,sub_self,mul_zero]
    have yv : Y01 c M t q = 0 := by rw [transverse,h.2.1,sub_self,mul_zero]
    exact ⟨checkY00 c M t q hc hM h, yv, checkY10 c M t q hc hM h,
      by rw [second_pole,z,mul_zero], z, checkX00 c M t q hc hM h,
      by rw [transverse_x c M t q,yv,zero_div], checkX10 c M t q hc hM h⟩

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem profile_iff (pin : Pivot.PinneyCase m) (q : Params) :
    Vanish m q ↔ Solved (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) q := by
  have hc := pin.signs.1
  have hM : 0 < Pivot.M m := lt_trans (mul_pos (by norm_num) hc) pin.signs.2
  exact (separate_rows pin q).trans
    (solve_rows (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) q hc.ne' hM.ne')

end QSR.Integration.Ord.Lead.Perm.Cubic
