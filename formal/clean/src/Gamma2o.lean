import Final2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f


noncomputable def gamma2o {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    ((((384*A^2)*p^7 +
    (13056*A^2 + 576*A*d - 768*A*j - 1920*A*w)*p^6) +
    ((18432*A^2 + 11136*A*d - 9216*A*j - 768*A*t - 26880*A*w - 192*R + 48*d^2 - 384*d*j - 576*d*w + 384*j^2 + 1152*j*w + 480*w^2)*p^5 +
    (-150528*A^2 - 9216*A*d + 49152*A*j + 8928*A*t + 42240*A*w - 672*L + 192*R + 96*Z + 864*d^2 + 384*d*j - 252*d*t - 8880*d*w - 3840*j^2 + 384*j*t - 1152*j*w + 1056*t*w - 1728*v + 23568*w^2)*p^4)) +
    (((-399360*A^2 - 104448*A*d + 113664*A*j - 9792*A*t + 414720*A*w - 1344*L - 960*Z + 2592*d^2 + 4224*d*j + 1416*d*t - 34464*d*w - 6144*j^2 - 2880*j*t + 12672*j*w - 66*t^2 - 9936*t*w - 1536*v + 118368*w^2)*p^3 +
    (-184320*A^2 - 72192*A*d - 36864*A*j - 25728*A*t + 407040*A*w + 4608*L + 768*R - 1536*Z + 2112*d^2 + 5376*d*j + 3504*d*t - 18048*d*w + 6144*j^2 - 768*j*t + 19200*j*w + 84*t^2 - 13344*t*w + 14592*v + 103872*w^2)*p^2) +
    ((98304*A^2 + 55296*A*d - 12288*A*j + 133632*A*t - 215040*A*w + 13056*L + 24576*R + 1536*Z + 1152*d^2 + 1728*d*t + 58368*d*w + 4608*j*t - 24576*j*w + 768*t^2 + 6336*t*w + 14592*v - 188928*w^2)*p^1 +
    (-49152*A^2 + 30720*A*d + 124416*A*t - 153600*A*w + 7680*L + 36864*R + 2304*d^2 - 6144*d*j + 1344*d*t + 36864*d*w - 3072*j*t + 30720*j*w - 96*t^2 + 16320*t*w - 13824*v - 208128*w^2))))

theorem gamma_spec2o {F : Type} [Field F] [CharZero F] (p A t w d j v L R Z : F) (np : p+2≠0) :
    gamma2o p A t w d j v L R Z - 5*p*numO2n p A t w d j v L R Z - numS2n p A t w d j v L R Z =
    3*(p+2)^2*factorQ2n p t (t*p/(p+2)^2) d j w L v := by
  let C := t*p/(p+2)^2
  have rel : (p+2)^2*C=t*p := mul_div_cancel₀ _ (pow_ne_zero _ np)
  change _ = 3*(p+2)^2*factorQ2n p t C d j w L v
  unfold gamma2o numO2n numS2n factorQ2n factorR2n factorG2n
  linear_combination (6*C*p^4 + 24*C*p^3 - 24*C*p^2 - 192*C*p - 192*C + 30*d*p^4 + 120*d*p^3 + 24*d*p^2 - 384*d*p - 384*d - 48*j*p^4 - 192*j*p^3 - 192*j*p^2 - 144*p^4*w + 6*p^3*t - 576*p^3*w - 528*p^2*w - 48*p*t + 192*p*w - 288*t + 192*w)*rel

end QSR.Integration.Ord.AxisField.Lower
