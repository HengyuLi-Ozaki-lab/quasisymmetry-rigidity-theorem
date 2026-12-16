import LinHAP
import JetsAP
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

noncomputable def netH (a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U T : F) :=
  144*M*a^2*n*t*w*z - 12*M*a^2*t^2*z + 312*M*a^2*t*w*z - 48*Q*a^4 - 48*Q*a^2*t*w*z + 480*T*a^2*n*s*t*z - 120*T*a^2*s^2*t^2 + 192*T*a^2*s*t*z + 48*U*a^2*t*w*z - 1536*X*a^4 + 12*X*a^2*n*t^2*z - 24*X*a^2*n*t*w*z - 60*X*a^2*s*t^2*w + 24*X*a^2*t^2*z + 1776*X*a^2*t*w*z + 576*Y*a^4 - 96*Y*a^2*n*t*w*z + 12*Y*a^2*t^2*z - 432*Y*a^2*t*w*z - 144*a^4*b*lam*t + 576*a^4*r6*t - 560*a^4*t - 96*a^4*w + 6*a^3*b^2*lam*s*t^2 - 336*a^3*b*n*t*z + 12*a^3*b*r6*s*t^2 - 288*a^3*b*r8*t + 24*a^3*b*s*t^2 - 720*a^3*b*t*z - 96*a^3*lam*t^2*w + 36*a^3*r7*t^2 - 432*a^3*r7*t*w - 24*a^2*b^2*r8*s*t^2 + 6*a^2*b*lam*s*t^2*w^2 - 36*a^2*b*r7*s*t^2*w - 36*a^2*lam^2*s*t*w + 24*a^2*n^2*t^2*ξ*z - 912*a^2*n^2*t*w*ξ*z + 520*a^2*n*s*z - 12*a^2*n*t^2*w*z - 48*a^2*n*t^2*ξ*z - 984*a^2*n*t*w^2*z + 1440*a^2*n*t*w*ξ*z - 24*a^2*r6*s*t^2*w^2 + 144*a^2*s*t^2*w^2 - 912*a^2*s*z - 96*a^2*t^2*w*z - 1200*a^2*t*w^2*z + 12*a*b*r8*s*t^2*w^2 - 96*a*lam*n*s*t*w*z + 36*a*n*r7*s*t*z + 156*n*s*t*w*z^2 + 156*s*t*w*z^2

theorem expandH (a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U : F) :
    2*RawAP.slopeH a b lam w t r5 r6 r7 r8 s z n X (Y-8*X) (Q-14*Y+72*X)
        (-n*ξ*z) ((-n*ξ*z)*(n+2)-z*X) ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
        (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))) +
    thirdH2l a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
      (s/t-w^2-a*b) (-4*s/t) (24*s/t) =
       netH a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U t⁻¹ := by
  unfold RawAP.slopeH thirdH2l netH
  ring

end QSR.Integration.Ord.AxisField.Lower.RawAP
