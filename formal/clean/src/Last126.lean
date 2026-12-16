import Assembly125
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 5500000
set_option maxRecDepth 10000

/-- The final coefficient agrees with the lift after using both
the leading cubic and the quartic relation. -/
theorem last126 {F : Type*} [Field F] [CharZero F] (t μ : F) (nu : μ ≠ 0)
    (cub : 11+32*t+μ*t*(1+2*t)=0) (qp : pol124 t μ=0) :
    let B := 19*t+30*t^2-13*(1/μ)
    let r := 2*((7+38*t)/μ+6*t+19*t^2+12*t^3)
    2*μ*(r-((32+μ*(1+4*t))*(t/μ)+t*(1+2*t)*((3+μ*t*(1+2*t))/2)+
      (1+t)*B+(19+60*t)*((1/μ+t+2*t^2)/2)-13*(-(1/μ))))+
      (6*t+4)*μ*(-B) = lift124 t μ := by
  dsimp only [lift124]
  unfold pol124 at qp
  linear_combination 2*(2*t+1)*(qp+t*μ*cub) +
    (61+132*t-2*μ*t*(1+4*t))*mul_inv_cancel₀ nu

end QSR.Integration.Ord.AxisField.Lower
