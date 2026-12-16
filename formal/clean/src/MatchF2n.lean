import DataO2n
import DataS2n
import DataT2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem matchF2n {F : Type} [Field F] [CharZero F] (p A t w d j v L R Z : F) (np : p+2≠0)
   (z : 8*(2*p^3+15*p^2+12*p+4)*((numO2n p A t w d j v L R Z)/(8*(p+2)))+(9*p^2+70*p+32)*((numS2n p A t w d j v L R Z)/(8*(p+2)))+(p+8)*((numT2n p A t w d j v L R Z)/(8*(p+2))) = 0) : 4*factorF2n (t*p/(p+2)^2) d j w L - p^2*(p+12)*factorG2n (t*p/(p+2)^2) d j w = 0 := by
  have nz := mul_ne_zero (show (8:F) ≠ 0 by norm_num) np
  have r : 8*(2*p^3+15*p^2+12*p+4)*(numO2n p A t w d j v L R Z)+(9*p^2+70*p+32)*(numS2n p A t w d j v L R Z)+(p+8)*(numT2n p A t w d j v L R Z) = 0 := by
    simp only [← add_div, ← mul_div_assoc] at z
    exact (div_eq_zero_iff.mp z).resolve_right nz
  let C := t*p/(p+2)^2
  have rel : (p+2)^2*C=t*p := mul_div_cancel₀ _ (pow_ne_zero _ np)
  have id : 24*(p+2)^5*(4*factorF2n C d j w L - p^2*(p+12)*factorG2n C d j w)=0 := by
    unfold numO2n numS2n numT2n at r
    unfold factorF2n factorG2n
    linear_combination r - (24*C*p^6 + 432*C*p^5 + 2016*C*p^4 + 3168*C*p^3 - 576*C*p^2 - 5760*C*p - 3840*C + 120*d*p^6 + 2160*d*p^5 + 10080*d*p^4 + 16992*d*p^3 + 4032*d*p^2 - 14976*d*p - 9984*d - 192*j*p^6 - 3456*j*p^5 - 16128*j*p^4 - 27648*j*p^3 - 9216*j*p^2 + 18432*j*p + 12288*j - 576*p^6*w + 24*p^5*t - 10368*p^5*w + 336*p^4*t - 48384*p^4*w + 576*p^3*t - 88032*p^3*w - 480*p^2*t - 58176*p^2*w - 960*p*t - 5760*p*w - 3840*w)*rel
  exact (mul_eq_zero.mp id).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ np))

end QSR.Integration.Ord.AxisField.Lower
