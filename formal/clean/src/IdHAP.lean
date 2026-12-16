import NetHAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAP
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK

variable {F : Type} [_root_.Field F] [CharZero F]

theorem identifyH (a b lam w t r5 r6 r7 r8 s z n L J H ξ : F)
    (na : a≠0) (nt : t≠0) (ns : s≠0) (nn : n≠0)
    (e1 : n*z*4=s*t) (e2 : s^2 = -4*a^2) (e3 : J*s=a*(r5-4*lam))
    (e4 : L*t^2=s) (e5 : H*s=a*lam) :
    let X := ax n t w L J-6*n*ξ
    let Y := ay n t w L J-12*n*ξ
    let Q := qxAP n t X Y
    let M := mxAP n t w L ξ
    let U := uxAP n t w L ξ
    2*RawAP.slopeH a b lam w t r5 r6 r7 r8 s z n X (Y-8*X) (Q-14*Y+72*X)
        (-n*ξ*z) ((-n*ξ*z)*(n+2)-z*X) ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
        (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))) +
    thirdH2l a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
      (s/t-w^2-a*b) (-4*s/t) (24*s/t) =
      -2*(6*a^2*t)*z*(resH n t w ξ L J H (a*b) (constC a b lam r6 r7 r8 w)
        (constD a b s lam r6 r7 r8 w)-n*ξ*(MixedAK.h0 n t w L)) := by
  intro X Y Q M U
  rw [expandH]
  have ez : z = s*t*n⁻¹/4 := by
    field_simp
    linear_combination e1
  have ej : J = a*(r5-4*lam)*s⁻¹ := by
    rw [←e3,mul_assoc,mul_inv_cancel₀ ns,mul_one]
  have el : L = s*(t⁻¹)^2 := by
    rw [←e4,mul_assoc,←mul_pow,mul_inv_cancel₀ nt,one_pow,mul_one]
  have eh : H = a*lam*s⁻¹ := by
    rw [←e5,mul_assoc,mul_inv_cancel₀ ns,mul_one]
  have ea : a⁻¹ = -4*a*(s⁻¹)^2 := by
    field_simp
    linear_combination e2
  let S := s⁻¹
  let T := t⁻¹
  let N := n⁻¹
  have ha : a^2+s^2/4=0 := by linear_combination e2/4
  have hs : s*S=1 := mul_inv_cancel₀ ns
  have ht : t*T=1 := mul_inv_cancel₀ nt
  have hn : n*N=1 := mul_inv_cancel₀ nn
  dsimp only [U,Q,M,Y,X]
  delta netH resH constC constD uxAP qxAP mxAP secQ0 ax ay MixedAK.h0 qu dm mu
  simp only [ez,ej,el,eh,div_eq_mul_inv,mul_inv_rev,inv_pow,ea]
  linear_combination (6*N^3*n*s*t^4 - 108*N^3*n*s*t^3*w - 288*N^2*T^2*s^2*t^3 - 1152*N^2*a^2*t + 9*N^2*n*s*t^4/2 - 102*N^2*n*s*t^3*w + 810*N^2*n*s*t^2*w^2 + 288*N^2*s^2*t - 6*N^2*s*t^4 + 147*N^2*s*t^3*w + 288*N*S^2*T*a*b*n*r8*s^2*t^2 + 432*N*S^2*T*a*n*r7*s^2*t^2*w + 48*N*S^2*a*b*n*r8*s*t^2*w^2 - 1152*N*S*T^2*a*lam*n*s^2*t^2 + 288*N*S*T^2*a*n*r5*s^2*t^2 + 480*N*S*a*lam*n*s*t^2*w - 120*N*S*a*n*r5*s*t^2*w + 3456*N*T^4*n*s^3*t^2 + 864*N*T^2*n^2*s^2*t^2*ξ - 270*N*T^2*n*s^2*t^3 - 2400*N*T^2*n*s^2*t^2*w - 180*N*T^2*s^2*t^3 + 2160*N*T^2*s^2*t^2*w - 36*N*T*b*lam*n*s^2*t^2 + 36*N*T*lam^2*n*s*t^2*w + 144*N*T*n*r6*s^2*t^2 + 120*N*T*n*s^2*t^2 + 48*N*T*s^2*t^2 - 96*N*a^2*n*t - 1440*N*a^2*t + 8640*N*a^2*w - 6*N*a*b^2*lam*n*s*t^2 - 12*N*a*b*n*r6*s*t^2 - 24*N*a*b*n*s*t^2 + 24*N*b^2*n*r8*s*t^2 - 6*N*b*lam*n*s*t^2*w^2 + 36*N*b*n*r7*s*t^2*w - 360*N*n^2*s*t^2*w*ξ + 24*N*n*r6*s*t^2*w^2 + 154*N*n*s^2*t - 30*N*n*s*t^3*w + 246*N*n*s*t^2*w^2 + 132*N*s^2*t - 2160*N*s^2*w - 9*N*s*t^4/2 + 141*N*s*t^3*w - 810*N*s*t^2*w^2 - 4608*S*a^3*lam + 1152*S*a^3*r5 + 1152*S*a*lam*s^2 - 480*S*a*lam*s*t^2*w - 288*S*a*r5*s^2 + 120*S*a*r5*s*t^2*w + 13824*T^2*a^2*s - 3456*T^2*s^3 + 1440*T^2*s^2*t^2*w - 120*T*s^2*t^2 - 144*a^2*b*lam*t + 3456*a^2*n*ξ + 576*a^2*r6*t - 464*a^2*t - 3840*a^2*w + 6*a*b^2*lam*s*t^2 + 12*a*b*r6*s*t^2 - 288*a*b*r8*t + 24*a*b*s*t^2 - 96*a*lam*t^2*w + 36*a*r7*t^2 - 432*a*r7*t*w - 24*b^2*r8*s*t^2 + 36*b*lam*s^2*t + 6*b*lam*s*t^2*w^2 - 36*b*r7*s*t^2*w - 36*lam^2*s*t*w - 864*n*s^2*ξ + 360*n*s*t^2*w*ξ - 144*r6*s^2*t - 24*r6*s*t^2*w^2 + 116*s^2*t + 960*s^2*w + 30*s*t^3*w - 246*s*t^2*w^2)*ha +
      (-72*N*S*T*a*b*n*r8*s^3*t^2 - 108*N*S*T*a*n*r7*s^3*t^2*w - 12*N*S*a*b*n*r8*s^2*t^2*w^2 + 288*N*T^2*a*lam*n*s^3*t^2 - 72*N*T^2*a*n*r5*s^3*t^2 - 72*N*T*a*b*n*r8*s^2*t^2 - 108*N*T*a*n*r7*s^2*t^2*w - 12*N*a*b*n*r8*s*t^2*w^2 - 120*N*a*lam*n*s^2*t^2*w + 30*N*a*n*r5*s^2*t^2*w - 288*a*lam*s^3 + 120*a*lam*s^2*t^2*w + 72*a*r5*s^3 - 30*a*r5*s^2*t^2*w)*hs +
      (72*N^2*T*s^4*t^2 + 72*N^2*s^4*t - 864*N*T^3*n*s^5*t - 864*N*T^2*n*s^5 + 288*N*T*a*lam*n*s^3*t - 72*N*T*a*n*r5*s^3*t - 216*N*T*n^2*s^4*t*ξ + 135*N*T*n*s^4*t^2/2 + 600*N*T*n*s^4*t*w + 45*N*T*s^4*t^2 - 540*N*T*s^4*t*w - 72*N*a*b*n*r8*s^2*t + 288*N*a*lam*n*s^3 - 72*N*a*n*r5*s^3 - 108*N*a*n*r7*s^2*t*w + 9*N*b*lam*n*s^4*t - 9*N*lam^2*n*s^3*t*w - 216*N*n^2*s^4*ξ - 36*N*n*r6*s^4*t + 75*N*n*s^4*t/2 + 600*N*n*s^4*w + 33*N*s^4*t - 540*N*s^4*w - 360*T*s^4*t*w + 30*s^4*t - 360*s^4*w)*ht +
      (-3*N^2*s^3*t^4/2 + 27*N^2*s^3*t^3*w - 9*N*s^3*t^4/8 + 141*N*s^3*t^3*w/4 - 405*N*s^3*t^2*w^2/2 - 864*T^2*s^5 + 3*a*b^2*lam*s^3*t^2/2 + 3*a*b*r6*s^3*t^2 - 72*a*b*r8*s^2*t - 12*a*b*r8*s*t^2*w^2 + 6*a*b*s^3*t^2 + 288*a*lam*s^3 - 144*a*lam*s^2*t^2*w - 72*a*r5*s^3 + 30*a*r5*s^2*t^2*w + 9*a*r7*s^2*t^2 - 108*a*r7*s^2*t*w - 6*b^2*r8*s^3*t^2 + 9*b*lam*s^4*t + 3*b*lam*s^3*t^2*w^2/2 - 9*b*r7*s^3*t^2*w - 9*lam^2*s^3*t*w - 216*n*s^4*ξ + 90*n*s^3*t^2*w*ξ - 36*r6*s^4*t - 6*r6*s^3*t^2*w^2 - s^4*t + 600*s^4*w + 15*s^3*t^3*w/2 - 123*s^3*t^2*w^2/2)*hn

end QSR.Integration.Ord.AxisField.Lower.RawAP
