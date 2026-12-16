import DataP2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem zeroP2n {F : Type} [Field F] [CharZero F] (a b l w t p5 p6 p7 p8 s d p : F)
    (hs : s≠0) (ht : t≠0) (ha : a≠0) (sq : s^2+4*a^2=0) (np : p+2≠0) :
    let A := s/t^2
    let j := a*(3*l-p5)/s
    let X := centerX2n p A t w d j
    let Y := centerY2n p A t w d j
    let B := centerB2n p A t w d j
    let dx := dx2k p t w A X Y B 1
    let dy := dy2k p t w A X Y B 1
    let ddy := ddy2l p t w A X Y B 1
    residualP2l a b l w t p5 p6 p7 p8 p s (s*t/(4*(p+2))) X Y B dx dy ddy (s/t-w^2-a*b)
      ((p-2)*s/t) ((p^2-8*p+4)*s/t) =
      numP2n p A t w d j (a*b) (profile2m a b l w p6 p7 p8 s) (profileB2m a b l w p6 p7 p8 s/t)
        (fixedZ2n a l d j w s)/(8*(p+2)) := by
  intro A j X Y B dx dy ddy
  have nz : s*t^2*((s*t)*(s*t/(4*(p+2)))) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ ht))
    apply mul_ne_zero _ (div_ne_zero (mul_ne_zero hs ht) (mul_ne_zero (by norm_num) np))
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ ha | norm_num
  unfold residualP2l
  rw [div_eq_iff nz]
  simp only [adjustP2l,quadP2k,deltaP2l,thirdP2l,
    f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,
    zero_mul,mul_zero,zero_add,add_zero,neg_zero,sub_zero,zero_pow (by decide : 1≠0),
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    zero_pow (by decide : 5≠0),zero_pow (by decide : 6≠0)]
  simp only [numP2n,profile2m,profileB2m,fixedZ2n,dx,dy,ddy,dx2k,dy2k,ddy2l,X,Y,B,centerX2n,
    centerY2n,centerB2n,A,j,div_eq_mul_inv,←inv_pow,mul_inv]
  linear_combination (32*a^2*s^2*t^3 + a*(s⁻¹)*p^4*((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*(-24*l + 8*p5) + a*(s⁻¹)*p^4*((p+2)⁻¹)^2*s^4*t^2*(-24*l + 8*p5) + a*(s⁻¹)*p^2*((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*(-480*l + 160*p5) + a*(s⁻¹)*p^2*((p+2)⁻¹)^2*s^4*t^2*(-480*l + 160*p5) + a*(s⁻¹)*p^2*((p+2)⁻¹)^2*s^3*t^3*(32*b*p8 + 48*p7*w) + a*(s⁻¹)*p^2*((p+2)⁻¹)*s^4*t^3*(t⁻¹)*(192*l - 64*p5) + a*(s⁻¹)*p^2*((p+2)⁻¹)*s^4*t^2*(192*l - 64*p5) + a*(s⁻¹)*p*((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*(-1152*l + 384*p5) + a*(s⁻¹)*p*((p+2)⁻¹)^2*s^4*t^2*(-1152*l + 384*p5) + a*(s⁻¹)*p*((p+2)⁻¹)^2*s^3*t^3*(128*b*p8 + 192*p7*w) + a*(s⁻¹)*p*((p+2)⁻¹)*s^4*t^3*(t⁻¹)*(384*l - 128*p5) + a*(s⁻¹)*p*((p+2)⁻¹)*s^4*t^2*(384*l - 128*p5) + a*(s⁻¹)*((p+2)⁻¹)^2*s^3*t^3*(128*b*p8 + 192*p7*w) + 4*l^2*p^2*((p+2)⁻¹)^2*s^3*t^3*w + 16*l^2*p*((p+2)⁻¹)^2*s^3*t^3*w + 16*l^2*((p+2)⁻¹)^2*s^3*t^3*w + 8*p^5*((p+2)⁻¹)^2*s^5*t^3*(t⁻¹)^3 + 8*p^5*((p+2)⁻¹)^2*s^5*t^2*(t⁻¹)^2 + 8*p^5*((p+2)⁻¹)^2*s^5*t*(t⁻¹) + 8*p^5*((p+2)⁻¹)^2*s^5 - 32*p^4*((p+2)⁻¹)^2*s^5*t^3*(t⁻¹)^3 - 32*p^4*((p+2)⁻¹)^2*s^5*t^2*(t⁻¹)^2 - 32*p^4*((p+2)⁻¹)^2*s^5*t*(t⁻¹) - 32*p^4*((p+2)⁻¹)^2*s^5 + p^4*((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*(8*d - 20*w) + p^4*((p+2)⁻¹)^2*s^4*t^2*(8*d - 20*w) - 8*p^4*((p+2)⁻¹)*s^5*t*(t⁻¹) - 8*p^4*((p+2)⁻¹)*s^5 - 192*p^3*((p+2)⁻¹)^2*s^5*t^3*(t⁻¹)^3 - 192*p^3*((p+2)⁻¹)^2*s^5*t^2*(t⁻¹)^2 - 192*p^3*((p+2)⁻¹)^2*s^5*t*(t⁻¹) - 192*p^3*((p+2)⁻¹)^2*s^5 + 5*p^3*((p+2)⁻¹)^2*s^4*t^4*(t⁻¹) - 40*p^3*((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*w + 5*p^3*((p+2)⁻¹)^2*s^4*t^3 - 40*p^3*((p+2)⁻¹)^2*s^4*t^2*w + 48*p^3*((p+2)⁻¹)*s^5*t*(t⁻¹) + 48*p^3*((p+2)⁻¹)*s^5 + 256*p^2*((p+2)⁻¹)^2*s^5*t^3*(t⁻¹)^3 + 256*p^2*((p+2)⁻¹)^2*s^5*t^2*(t⁻¹)^2 + 256*p^2*((p+2)⁻¹)^2*s^5*t*(t⁻¹) + 256*p^2*((p+2)⁻¹)^2*s^5 - 38*p^2*((p+2)⁻¹)^2*s^4*t^4*(t⁻¹) + p^2*((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*(24*d - 200*w) + p^2*((p+2)⁻¹)^2*s^4*t^3*(-4*b*l + 16*p6 - 38) + p^2*((p+2)⁻¹)^2*s^4*t^2*(24*d - 200*w) - 128*p^2*((p+2)⁻¹)*s^5*t^3*(t⁻¹)^3 - 128*p^2*((p+2)⁻¹)*s^5*t^2*(t⁻¹)^2 + 96*p^2*((p+2)⁻¹)*s^5*t*(t⁻¹) + 96*p^2*((p+2)⁻¹)*s^5 + p^2*((p+2)⁻¹)*s^4*t^3*(t⁻¹)*(-32*d + 216*w) + p^2*((p+2)⁻¹)*s^4*t^2*(-32*d + 216*w) + 1664*p*((p+2)⁻¹)^2*s^5*t^3*(t⁻¹)^3 + 1664*p*((p+2)⁻¹)^2*s^5*t^2*(t⁻¹)^2 + 1664*p*((p+2)⁻¹)^2*s^5*t*(t⁻¹) + 1664*p*((p+2)⁻¹)^2*s^5 - 96*p*((p+2)⁻¹)^2*s^4*t^4*(t⁻¹) + p*((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*(224*d - 960*w) + p*((p+2)⁻¹)^2*s^4*t^3*(-16*b*l + 64*p6 - 96) + p*((p+2)⁻¹)^2*s^4*t^2*(224*d - 960*w) - 512*p*((p+2)⁻¹)*s^5*t^3*(t⁻¹)^3 - 512*p*((p+2)⁻¹)*s^5*t^2*(t⁻¹)^2 - 448*p*((p+2)⁻¹)*s^5*t*(t⁻¹) - 448*p*((p+2)⁻¹)*s^5 - 8*p*((p+2)⁻¹)*s^4*t^4*(t⁻¹) + p*((p+2)⁻¹)*s^4*t^3*(t⁻¹)*(-96*d + 496*w) + p*((p+2)⁻¹)*s^4*t^2*(-96*d + 496*w) + 1536*((p+2)⁻¹)^2*s^5*t^3*(t⁻¹)^3 + 1536*((p+2)⁻¹)^2*s^5*t^2*(t⁻¹)^2 + 1536*((p+2)⁻¹)^2*s^5*t*(t⁻¹) + 1536*((p+2)⁻¹)^2*s^5 + ((p+2)⁻¹)^2*s^4*t^3*(t⁻¹)*(224*d - 1120*w) + ((p+2)⁻¹)^2*s^4*t^3*(-16*b*l + 64*p6) + ((p+2)⁻¹)^2*s^4*t^2*(224*d - 1120*w) - 512*((p+2)⁻¹)*s^5*t^3*(t⁻¹)^3 - 512*((p+2)⁻¹)*s^5*t^2*(t⁻¹)^2 - 768*((p+2)⁻¹)*s^5*t*(t⁻¹) - 768*((p+2)⁻¹)*s^5 - 16*((p+2)⁻¹)*s^4*t^4*(t⁻¹) + ((p+2)⁻¹)*s^4*t^3*(t⁻¹)*(-64*d + 128*w) - 16*((p+2)⁻¹)*s^4*t^3 + ((p+2)⁻¹)*s^4*t^2*(-64*d + 128*w))*(mul_inv_cancel₀ ht) + (a^2*(s⁻¹)*p^3*((p+2)⁻¹)^2*s^2*t^4*(72*l^2 - 48*l*p5 + 8*p5^2) + a^2*(s⁻¹)*p^2*((p+2)⁻¹)^2*s^2*t^4*(144*l^2 - 96*l*p5 + 16*p5^2) + a^2*(s⁻¹)*p^2*((p+2)⁻¹)*s^2*t^4*(-72*l^2 + 48*l*p5 - 8*p5^2) + a^2*p^3*((p+2)⁻¹)^2*s*t^4*(72*l^2 - 48*l*p5 + 8*p5^2) + a^2*p^2*((p+2)⁻¹)^2*s*t^4*(144*l^2 - 96*l*p5 + 16*p5^2) + a^2*p^2*((p+2)⁻¹)*s*t^4*(-72*l^2 + 48*l*p5 - 8*p5^2) + 16*a*b*(s⁻¹)*p^2*p8*((p+2)⁻¹)^2*s^2*t^4*w^2 + 64*a*b*(s⁻¹)*p*p8*((p+2)⁻¹)^2*s^2*t^4*w^2 + 64*a*b*(s⁻¹)*p8*((p+2)⁻¹)^2*s^2*t^4*w^2 + 16*a*b*p^2*p8*((p+2)⁻¹)^2*s*t^4*w^2 + 64*a*b*p*p8*((p+2)⁻¹)^2*s*t^4*w^2 + 64*a*b*p8*((p+2)⁻¹)^2*s*t^4*w^2 + a*p^4*((p+2)⁻¹)^2*s^3*t^2*(-24*l + 8*p5) + a*p^3*((p+2)⁻¹)^2*s^2*t^4*(-24*d*l + 8*d*p5 + 96*l*w - 32*p5*w) + a*p^3*((p+2)⁻¹)*s^3*t^2*(24*l - 8*p5) + a*p^2*((p+2)⁻¹)^2*s^3*t^2*(-480*l + 160*p5) + a*p^2*((p+2)⁻¹)^2*s^2*t^5*(-6*l + 2*p5) + a*p^2*((p+2)⁻¹)^2*s^2*t^4*(-72*d*l + 24*d*p5 + 324*l*w - 108*p5*w) + a*p^2*((p+2)⁻¹)^2*s^2*t^3*(32*b*p8 + 48*p7*w) + a*p^2*((p+2)⁻¹)*s^3*t^2*(-48*l + 16*p5) + a*p^2*((p+2)⁻¹)*s^2*t^4*(24*d*l - 8*d*p5 - 96*l*w + 32*p5*w) + a*p*((p+2)⁻¹)^2*s^3*t^2*(-1152*l + 384*p5) + a*p*((p+2)⁻¹)^2*s^2*t^5*(-12*l + 4*p5) + a*p*((p+2)⁻¹)^2*s^2*t^4*(-48*d*l + 16*d*p5 + 264*l*w - 88*p5*w) + a*p*((p+2)⁻¹)^2*s^2*t^3*(128*b*p8 + 192*p7*w) + a*p*((p+2)⁻¹)*s^3*t^2*(576*l - 192*p5) + a*p*((p+2)⁻¹)*s^2*t^5*(6*l - 2*p5) + a*p*((p+2)⁻¹)*s^2*t^4*(24*d*l - 8*d*p5 - 132*l*w + 44*p5*w) + a*((p+2)⁻¹)^2*s^2*t^3*(128*b*p8 + 192*p7*w))*(mul_inv_cancel₀ hs) +
    (a^2*p^2*((p+2)⁻¹)*s*t^4*(72*l^2 - 48*l*p5 + 8*p5^2) + 8*a^2*s^2*t^3 + 16*a*b*p*p8*((p+2)⁻¹)*s*t^4*w^2 + 32*a*b*p8*((p+2)⁻¹)*s*t^4*w^2 + 16*a*b*p8*s*t^4*w^2 + a*p^3*((p+2)⁻¹)*s^3*t^2*(-24*l + 8*p5) + a*p^2*((p+2)⁻¹)*s^3*t^2*(48*l - 16*p5) + a*p^2*((p+2)⁻¹)*s^2*t^4*(-24*d*l + 8*d*p5 + 96*l*w - 32*p5*w) + a*p*((p+2)⁻¹)*s^3*t^4*(-2*b^2*l - 4*b*p6 + 8*b) + a*p*((p+2)⁻¹)*s^3*t^2*(-576*l + 192*p5) + a*p*((p+2)⁻¹)*s^2*t^5*(-6*l + 2*p5) + a*p*((p+2)⁻¹)*s^2*t^4*(-24*d*l + 8*d*p5 + 132*l*w - 44*p5*w) + a*p*((p+2)⁻¹)*s^2*t^3*(32*b*p8 + 48*p7*w) + a*((p+2)⁻¹)*s^3*t^4*(-4*b^2*l - 8*b*p6 + 36*b) + a*((p+2)⁻¹)*s^2*t^3*(64*b*p8 + 96*p7*w) + a*s^3*t^4*(-2*b^2*l - 4*b*p6 + 8*b) + a*s^2*t^3*(32*b*p8 + 48*p7*w) - 16*d*p^2*((p+2)⁻¹)*s^4*t^2 + 2*d*p^2*s^4*t^2 + 4*l^2*p*((p+2)⁻¹)*s^3*t^3*w + 8*l^2*((p+2)⁻¹)*s^3*t^3*w + 4*l^2*s^3*t^3*w + 8*p^4*((p+2)⁻¹)*s^5 - 48*p^3*((p+2)⁻¹)*s^5 + p^3*((p+2)⁻¹)*s^4*t^2*(8*d - 20*w) - 96*p^2*((p+2)⁻¹)*s^5 + 5*p^2*((p+2)⁻¹)*s^4*t^3 + p^2*((p+2)⁻¹)*s^3*t^4*(2*d^2 - 16*d*w + 30*w^2) + 448*p*((p+2)⁻¹)*s^5 + p*((p+2)⁻¹)*s^4*t^3*(-4*b*l + 16*p6 - 48) + p*((p+2)⁻¹)*s^4*t^2*(56*d - 200*w) + p*((p+2)⁻¹)*s^3*t^5*(d - 4*w) + p*((p+2)⁻¹)*s^3*t^4*(8*b^2*p8 - 2*b*l*w^2 + 12*b*p7*w + 4*d^2 - 48*d*w + 8*p6*w^2 + 118*w^2) + 2*p*s^4*t^3 + 56*p*s^4*t^2*w + 768*((p+2)⁻¹)*s^5 + ((p+2)⁻¹)*s^4*t^3*(-8*b*l + 32*p6) + ((p+2)⁻¹)*s^4*t^2*(112*d - 560*w) + ((p+2)⁻¹)*s^3*t^6/8 + ((p+2)⁻¹)*s^3*t^5*(d - 31*w/2) + ((p+2)⁻¹)*s^3*t^4*(16*b^2*p8 - 4*b*l*w^2 + 24*b*p7*w + 2*d^2 - 42*d*w + 16*p6*w^2 + 136*w^2) + s^4*t^3*(-4*b*l + 16*p6 - 22) + s^4*t^2*(-8*d - 56*w) + s^3*t^4*(8*b^2*p8 - 2*b*l*w^2 + 12*b*p7*w + 8*p6*w^2 + 8*w^2))*(mul_inv_cancel₀ np) + (a*s*t^4*(-2*b^2*l - 4*b*p6 + 8*b) + 2*d*p^2*s^2*t^2 + 4*l^2*s*t^3*w + 2*p*s^2*t^3 + 56*p*s^2*t^2*w + 4*((p+2)⁻¹)*s^2*t^3 + s^2*t^3*(-4*b*l + 16*p6 - 22) + s^2*t^2*(-8*d - 56*w) + s*t^4*(8*b^2*p8 - 2*b*l*w^2 + 12*b*p7*w + 8*p6*w^2 + 8*w^2))*sq

end QSR.Integration.Ord.AxisField.Lower
