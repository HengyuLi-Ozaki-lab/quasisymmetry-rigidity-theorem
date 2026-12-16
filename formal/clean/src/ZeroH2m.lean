import Data2m
import DescendH2l
import ZeroP2m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem zeroH2m {F : Type} [Field F] [CharZero F] (a b l w t p5 p6 p7 p8 s d : F)
    (hs : s≠0) (ht : t≠0) (ha : a≠0) (sq : s^2+4*a^2=0) :
    let A := s/t^2
    let X := -d-t+5*w
    let Y := 8*A+d/2+t/8-5*w/2
    let B := 16*A+4*d+3*t/2-20*w
    let dx := dx2k 0 t w A X Y B 1
    let dy := dy2k 0 t w A X Y B 1
    let ddy := ddy2l 0 t w A X Y B 1
    residualH2l a b l w t p5 p6 p7 p8 0 s (s*t/(4*(0+2))) X Y B dx dy ddy (s/t-w^2-a*b) ((0-2)*s/t) ((0^2-8*0+4)*s/t) =
      fixedH2m (s/t^2) t w d (a*(3*l-p5)/s) (a*b) (profile2m a b l w p6 p7 p8 s) (profileB2m a b l w p6 p7 p8 s/t) := by
  intro A X Y B dx dy ddy
  have nz : (s*t^2*((-6*a^2*t)*(s*t/(4*(0+2))))) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ ht))
    apply mul_ne_zero _ (div_ne_zero (mul_ne_zero hs ht) (by norm_num))
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ ha | norm_num
  unfold residualH2l
  rw [div_eq_iff nz]
  simp only [adjustH2l,quadH2k,deltaH2l,thirdH2l,
    f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,
    zero_mul,mul_zero,zero_add,add_zero,neg_zero,sub_zero,zero_pow (by decide : 1≠0),
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_pow (by decide : 5≠0),zero_pow (by decide : 6≠0)]
  simp only [fixedH2m,profile2m,profileB2m,dx,dy,ddy,dx2k,dy2k,ddy2l,A,X,Y,B,
    zero_mul,mul_zero,zero_add,add_zero,neg_zero,sub_zero,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0)]
  simp only [div_eq_mul_inv,←inv_pow]
  linear_combination (-336*s^3*t^2*w - 84*s^2*d*t^4*w - 51*s^2*t^5*w + 420*s^2*t^4*w^2 + 144*s*a^2*t^3 + 1152*s*a^2*t^2*w + 96*s*a*l*t^4*w - 36*s*a*p7*t^4 - 48*a*b*p8*t^4*w^2)*sq + (-96*a^2*s^3*t^4*(t⁻¹) - 192*a^2*s^3*t^3*(t⁻¹)*w - 192*a^2*s^3*t^2*w - 336*s^5*t^3*(t⁻¹)*w - 336*s^5*t^2*w)*(mul_inv_cancel₀ ht) + (-192*a^3*b*(s⁻¹)*p8*s*t^4*w^2 - 192*a^3*b*p8*t^4*w^2)*(mul_inv_cancel₀ hs)

end QSR.Integration.Ord.AxisField.Lower
