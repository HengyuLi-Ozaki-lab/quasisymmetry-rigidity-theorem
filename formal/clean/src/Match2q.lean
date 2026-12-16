import HeadTwo2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

theorem square_spec2q {F : Type} [Field F] [CharZero F] (a b l r5 r6 r7 r8 s u t w X Y B : F)
    (ns : s≠0) (nt : t≠0) :
    square2q a b l r5 r6 r7 r8 s u t w X Y B = s^2*t^3*(t*data2q a b l r5 r6 r7 r8 s (u-2) t w X Y B) := by
  unfold data2q
  rw [sub_add_cancel]
  unfold square2q quad2q profile2m profileB2m
  simp only [div_eq_mul_inv]
  linear_combination (s^2*t^4*(t⁻¹)^2*(4608*a*l*u^5 - 29184*a*l*u^4 + 33792*a*l*u^3 - 768*a*r5*u^5 + 3072*a*r5*u^4) + s*(s⁻¹)*t^4*(-5376*a*b*r8*u^4*w^2 + 32256*a*b*r8*u^3*w^2 - 27648*a*b*r8*u^2*w^2) + s*t^5*(480*a*l*u^3 - 2688*a*l*u^2 - 8064*a*l*u - 192*a*r5*u^3 + 1920*a*r5*u^2 - 768*a*r5*u) + s*t^4*(t⁻¹)*(-1536*a*b*r8*u^5 + 16896*a*b*r8*u^4 - 73728*a*b*r8*u^3 + 165888*a*b*r8*u^2 - 2304*a*r7*u^5*w + 25344*a*r7*u^4*w - 110592*a*r7*u^3*w + 248832*a*r7*u^2*w) + s*t^4*(-1152*B*a*l*u^3 + 3456*B*a*l*u^2 - 6912*B*a*l*u + 192*B*a*r5*u^3 + 2304*X*a*l*u^3 - 8448*X*a*l*u^2 - 13824*X*a*l*u - 768*X*a*r5*u^3 + 3840*X*a*r5*u^2 + 3840*Y*a*l*u^3 - 1536*Y*a*l*u^2 - 768*Y*a*r5*u^3 + 6912*a*l*u^4*w - 39552*a*l*u^3*w + 99840*a*l*u^2*w - 96768*a*l*u*w - 2496*a*r5*u^4*w + 11520*a*r5*u^3*w - 13056*a*r5*u^2*w) + t^4*(-5376*a*b*r8*u^4*w^2 + 32256*a*b*r8*u^3*w^2 - 27648*a*b*r8*u^2*w^2)) * (mul_inv_cancel₀ ns) +
    (s^4*t^3*(t⁻¹)^3*(1536*u^6 - 24576*u^5 + 73728*u^4) + s^4*t^2*(t⁻¹)^2*(1536*u^6 - 24576*u^5 + 73728*u^4) + s^4*t*(t⁻¹)*(1536*u^6 - 24576*u^5 + 73728*u^4) + s^4*(1536*u^6 - 24576*u^5 + 73728*u^4) + s^3*t^4*(t⁻¹)*(1200*u^5 - 19776*u^4 + 103872*u^3 - 211584*u^2 + 122112*u) + s^3*t^3*(t⁻¹)*(-768*B*u^4 + 6144*B*u^3 - 2304*X*u^4 + 4608*X*u^3 + 38400*X*u^2 + 6144*Y*u^4 - 36864*Y*u^3 + 1536*u^6*w - 2880*u^5*w - 94848*u^4*w + 271872*u^3*w - 253440*u^2*w) + s^3*t^3*(192*b*l*u^5 - 2112*b*l*u^4 + 9216*b*l*u^3 - 20736*b*l*u^2 - 768*r6*u^5 + 8448*r6*u^4 - 36864*r6*u^3 + 82944*r6*u^2 + 1200*u^5 - 19776*u^4 + 103872*u^3 - 211584*u^2 + 122112*u) + s^3*t^2*(-768*B*u^4 + 6144*B*u^3 - 2304*X*u^4 + 4608*X*u^3 + 38400*X*u^2 + 6144*Y*u^4 - 36864*Y*u^3 + 1536*u^6*w - 2880*u^5*w - 94848*u^4*w + 271872*u^3*w - 253440*u^2*w) + s^2*t^3*(t⁻¹)*(4608*a*l*u^5 - 29184*a*l*u^4 + 33792*a*l*u^3 - 768*a*r5*u^5 + 3072*a*r5*u^4) + s^2*t^3*(-192*l^2*u^5*w + 2112*l^2*u^4*w - 9216*l^2*u^3*w + 20736*l^2*u^2*w) + s^2*t^2*(4608*a*l*u^5 - 29184*a*l*u^4 + 33792*a*l*u^3 - 768*a*r5*u^5 + 3072*a*r5*u^4) + s*t^3*(-1536*a*b*r8*u^5 + 16896*a*b*r8*u^4 - 73728*a*b*r8*u^3 + 165888*a*b*r8*u^2 - 2304*a*r7*u^5*w + 25344*a*r7*u^4*w - 110592*a*r7*u^3*w + 248832*a*r7*u^2*w)) * (mul_inv_cancel₀ nt)

end QSR.Integration.Ord.AxisField.Lower
