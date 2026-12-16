import Data2m
import DescendG2l
import ZeroH2m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem zeroG2m {F : Type} [Field F] [CharZero F] (a b l w t p5 p6 p7 p8 s d : F)
    (hs : s≠0) (ht : t≠0) (ha : a≠0) (sq : s^2+4*a^2=0) :
    let A := s/t^2
    let X := -d-t+5*w
    let Y := 8*A+d/2+t/8-5*w/2
    let B := 16*A+4*d+3*t/2-20*w
    let dx := dx2k 0 t w A X Y B 1
    let dy := dy2k 0 t w A X Y B 1
    let ddy := ddy2l 0 t w A X Y B 1
    residualG2l a b l w t p5 p6 p7 p8 0 s (s*t/(4*(0+2))) X Y B dx dy ddy (s/t-w^2-a*b) ((0-2)*s/t) ((0^2-8*0+4)*s/t) =
      fixedG2m (s/t^2) t w d (a*(3*l-p5)/s) (a*b) (profile2m a b l w p6 p7 p8 s) (profileB2m a b l w p6 p7 p8 s/t) := by
  intro A X Y B dx dy ddy
  have nz : (s*t^2*((-16*a^2*s*t)*(s*t/(4*(0+2))))) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ ht))
    apply mul_ne_zero _ (div_ne_zero (mul_ne_zero hs ht) (by norm_num))
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ ha | norm_num
  unfold residualG2l
  rw [div_eq_iff nz]
  simp only [adjustG2l,quadG2k,deltaG2l,thirdG2l,
    f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,
    zero_mul,mul_zero,zero_add,add_zero,neg_zero,sub_zero,zero_pow (by decide : 1≠0),
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_pow (by decide : 5≠0),zero_pow (by decide : 6≠0)]
  simp only [fixedG2m,profile2m,profileB2m,dx,dy,ddy,dx2k,dy2k,ddy2l,A,X,Y,B,
    zero_mul,mul_zero,zero_add,add_zero,neg_zero,sub_zero,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0)]
  simp only [div_eq_mul_inv,←inv_pow]
  linear_combination (-10880*s^5 - 2720*s^4*d*t^2 - 1352*s^4*t^3 + 11536*s^4*t^2*w - 83*s^3*d*t^5 - 516*s^3*d*t^4*w - 381*s^3*t^6/8 + 443*s^3*t^5*w/2 + 2580*s^3*t^4*w^2 - 816*s^2*a^2*b*l*t^3 + 1824*s^2*a^2*d*t^2 + 1344*s^2*a^2*p6*t^3 + 6032*s^2*a^2*t^3 + 43232*s^2*a^2*t^2*w + 1152*s^2*a*b*p8*t^3 + 60*s^2*a*l*t^5 + 768*s^2*a*l*t^3*w^2 + 2112*s^2*a*p7*t^3*w - 248*s*a^3*b^2*l*t^4 - 496*s*a^3*b*p6*t^4 + 32*s*a^3*b*t^4 + 21504*s*a^3*l*t^2 + 992*s*a^2*b^2*p8*t^4 - 72*s*a^2*b*l*t^5*w - 248*s*a^2*b*l*t^4*w^2 + 216*s*a^2*b*p7*t^5 + 1488*s*a^2*b*p7*t^4*w + 480*s*a^2*d*t^4*w + 96*s*a^2*l^2*t^4 + 816*s*a^2*l^2*t^3*w + 1008*s*a^2*p6*t^5*w + 992*s*a^2*p6*t^4*w^2 - 864*s*a^2*t^5*w + 4448*s*a^2*t^4*w^2 - 576*s*a*b*p8*t^5*w - 288*s*a*l*t^5*w^3 - 792*s*a*p7*t^5*w^2)*sq + (14208*a^4*s^2*t^3 + 21504*a^3*l*s^3*t^3*(t⁻¹) + 21504*a^3*l*s^3*t^2 + 816*a^2*l^2*s^3*t^3*w - 43520*a^2*s^5*t^3*(t⁻¹)^3 - 43520*a^2*s^5*t^2*(t⁻¹)^2 - 43520*a^2*s^5*t*(t⁻¹) - 43520*a^2*s^5 + (s⁻¹)*s^3*t^3*(6528*a^3*b*p8 + 9792*a^3*p7*w) - 10880*s^7*t*(t⁻¹) - 10880*s^7 - 332*s^6*t^4*(t⁻¹) - 2064*s^6*t^3*(t⁻¹)*w - 332*s^6*t^3 - 2064*s^6*t^2*w + s^4*t^4*(t⁻¹)*(-1920*a^2*p6 - 1552*a^2 + 1152*a*b*p8 + 768*a*l*w^2 + 2112*a*p7*w) + s^4*t^3*(t⁻¹)*(-9056*a^2*d + 89376*a^2*w) + s^4*t^3*(-816*a^2*b*l + 1344*a^2*p6 + 624*a^2 + 1152*a*b*p8 + 768*a*l*w^2 + 2112*a*p7*w) + s^4*t^2*(-9056*a^2*d + 89376*a^2*w))*(mul_inv_cancel₀ ht) + (1984*a^3*b*(s⁻¹)*p8*s^2*t^4*w^2 + 1984*a^3*b*p8*s*t^4*w^2 + s^2*t^5*(576*a^3*l - 192*a^3*p5) + s^2*t^4*(576*a^3*d*l - 192*a^3*d*p5 - 2304*a^3*l*w + 768*a^3*p5*w) + s^2*t^3*(6528*a^3*b*p8 + 9792*a^3*p7*w))*(mul_inv_cancel₀ hs)

end QSR.Integration.Ord.AxisField.Lower
