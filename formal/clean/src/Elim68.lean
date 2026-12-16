import ElimNorm68
import ElimScale68

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 13000000
set_option maxRecDepth 9000

/-- The six regular-branch equations cannot hold at independent w and u.
The constant c is arbitrary. This places no hypothesis on the heights
of x, y, dx, dy and ddy at the second valuation. -/
theorem elim68 {F : Type} [Field F] [Algebra ℂ F] (c : ℂ)
    (w u x y dx dy ddy : F) (ind : AlgebraicIndependent ℂ ![w,u])
    (a : A68 (algebraMap ℂ F c) w u x y dx dy ddy = 0)
    (r : R68 (algebraMap ℂ F c) w u x y dx dy ddy = 0)
    (da : DA68 (algebraMap ℂ F c) w u x y dx dy ddy = 0)
    (dda : DDA68 (algebraMap ℂ F c) w u x y dx dy ddy = 0)
    (dr : DR68 (algebraMap ℂ F c) w u x y dx dy ddy = 0)
    (g : G68 (algebraMap ℂ F c) w u x y dx dy ddy = 0) : False := by
  obtain ⟨nw,O,lo,hc,hu⟩ := elim_center68 c ind
  exact elim_normalized68 lo hc hu (elim_scale_A68 nw a)
    (elim_scale_R68 nw r) (elim_scale_DA68 nw da)
    (elim_scale_DDA68 nw dda) (elim_scale_DR68 nw dr) (elim_scale_G68 nw g)

end QSR.Integration.Ord.AxisField.Lower
