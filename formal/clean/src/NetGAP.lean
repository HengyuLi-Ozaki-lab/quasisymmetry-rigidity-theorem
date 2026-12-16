import LinGAP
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

noncomputable def netG (a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U T : F) :=
  -288*M*a^3*lam*n*t*z + 2112*M*a^3*lam*t*z + 288*M*a^2*n^2*t*z^2 - 4080*M*a^2*n*s*t*w*z + 5280*M*a^2*n*t*z^2 - 240*M*a^2*r6*s*t^2*z + 600*M*a^2*s*t^2*z + 5248*M*a^2*s*t*w*z + 1312*M*a^2*t*z^2 + 144*M*a*b*r8*s*t^2*z + 96*M*a*lam*s*t^2*w^2*z + 264*M*a*r7*s*t^2*w*z + 128*Q*a^4*s + 192*Q*a^3*lam*t*z - 96*Q*a^2*n*t*z^2 + 1600*Q*a^2*s*t*w*z - 1408*Q*a^2*t*z^2 - 5344*T*a^4*s*t^2 - 3456*T*a^2*n*s^2*t*z + 3392*T*a^2*s^2*t*z - 96*U*a^3*lam*t*z + 96*U*a^2*n*t*z^2 - 1360*U*a^2*s*t*w*z + 1024*U*a^2*t*z^2 - 240*X*a^4*r6*t^3 + 4096*X*a^4*s + 576*X*a^4*t^3 - 9440*X*a^4*t^2*w + 144*X*a^3*b*r8*t^3 + 1440*X*a^3*lam*s*t^2 + 96*X*a^3*lam*t^3*w^2 + 6144*X*a^3*lam*t*z - 480*X*a^3*r5*s*t^2 + 264*X*a^3*r7*t^3*w - 2304*X*a^2*n^2*t*z^2 - 240*X*a^2*n*r6*s*t^2*z + 552*X*a^2*n*s*t^2*z - 11120*X*a^2*n*s*t*w*z + 3296*X*a^2*n*t*z^2 - 768*X*a^2*s*t^2*z + 4512*X*a^2*s*t*w*z - 7872*X*a^2*t*z^2 + 144*X*a*b*n*r8*s*t^2*z + 96*X*a*lam*n*s*t^2*w^2*z + 264*X*a*n*r7*s*t^2*w*z - 3360*Y*a^4*s + 480*Y*a^4*t^2*w + 288*Y*a^3*lam*n*t*z - 168*Y*a^3*lam*s*t^2 - 2304*Y*a^3*lam*t*z + 48*Y*a^3*r5*s*t^2 - 192*Y*a^2*n^2*t*z^2 + 3104*Y*a^2*n*s*t*w*z - 5120*Y*a^2*n*t*z^2 - 9952*Y*a^2*s*t*w*z + 4768*Y*a^2*t*z^2 + 200*a^5*b^2*lam*t^2 + 400*a^5*b*r6*t^2 + 4032*a^5*b*t^2 - 67584*a^5*lam - 800*a^4*b^2*r8*t^2 + 2192*a^4*b*lam*s*t + 72*a^4*b*lam*t^3*w + 200*a^4*b*lam*t^2*w^2 - 216*a^4*b*r7*t^3 - 1200*a^4*b*r7*t^2*w - 48*a^4*lam^2*t^2 - 2192*a^4*lam^2*t*w + 17888*a^4*n*z - 1088*a^4*r6*s*t - 1008*a^4*r6*t^3*w - 800*a^4*r6*t^2*w^2 - 5184*a^4*s*t - 175712*a^4*s*w + 1344*a^4*t^3*w - 11008*a^4*t^2*w^2 - 11840*a^4*z + 6176*a^3*b*n*s*t*z - 224*a^3*b*r8*s*t + 576*a^3*b*r8*t^3*w + 400*a^3*b*r8*t^2*w^2 + 2896*a^3*b*s*t*z + 3072*a^3*lam*n^2*t*ξ*z - 336*a^3*lam*n*t^2*z + 5760*a^3*lam*n*t*w*z + 528*a^3*lam*s*t^2*w - 3072*a^3*lam*s*t*w^2 + 288*a^3*lam*t^3*w^3 + 1152*a^3*lam*t^2*z - 384*a^3*lam*t*w*z + 96*a^3*n*r5*t^2*z - 576*a^3*n*r7*t*z - 480*a^3*r5*s*t^2*w - 192*a^3*r5*t^2*z + 144*a^3*r7*s*t^2 - 1872*a^3*r7*s*t*w + 792*a^3*r7*t^3*w^2 + 72*a^2*b*lam*n*s*t^2*w*z - 216*a^2*b*n*r7*s*t^2*z - 336*a^2*lam^2*n*s*t*z + 576*a^2*lam^2*s*t*z - 10688*a^2*n^3*t*ξ*z^2 - 480*a^2*n^2*r6*s*t^2*ξ*z - 240*a^2*n^2*r6*t^2*z^2 + 816*a^2*n^2*s*t^2*ξ*z - 9360*a^2*n^2*s*t*w*ξ*z + 576*a^2*n^2*t^2*z^2 + 2096*a^2*n^2*t*w*z^2 - 384*a^2*n^2*t*ξ*z^2 - 408*a^2*n*r6*s*t^2*w*z - 1440*a^2*n*r6*t^2*z^2 - 216*a^2*n*s*t^2*w*z - 1536*a^2*n*s*t^2*ξ*z + 2224*a^2*n*s*t*w^2*z - 21920*a^2*n*s*t*w*ξ*z + 3792*a^2*n*t^2*z^2 + 8688*a^2*n*t*w*z^2 - 1200*a^2*r6*s*t^2*w*z - 768*a^2*s*t^2*w*z - 35232*a^2*s*t*w^2*z + 1152*a^2*t^2*z^2 + 18608*a^2*t*w*z^2 + 288*a*b*n^2*r8*s*t^2*ξ*z + 144*a*b*n^2*r8*t^2*z^2 + 216*a*b*n*r8*s*t^2*w*z + 864*a*b*n*r8*t^2*z^2 + 720*a*b*r8*s*t^2*w*z + 192*a*lam*n^2*s*t^2*w^2*ξ*z - 528*a*lam*n^2*s*t*z^2 + 96*a*lam*n^2*t^2*w^2*z^2 + 48*a*lam*n*s*t^2*w^3*z - 384*a*lam*n*s*t*z^2 + 576*a*lam*n*t^2*w^2*z^2 + 480*a*lam*s*t^2*w^3*z + 528*a*n^2*r7*s*t^2*w*ξ*z + 264*a*n^2*r7*t^2*w*z^2 + 132*a*n*r7*s*t^2*w^2*z + 1584*a*n*r7*t^2*w*z^2 + 1320*a*r7*s*t^2*w^2*z + 768*n^2*s*t*z^3 + 672*n*s*t*z^3

theorem expandG (a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U : F) :
    2*RawAP.slopeG a b lam w t r5 r6 r7 r8 s z n X (Y-8*X) (Q-14*Y+72*X)
        (-n*ξ*z) ((-n*ξ*z)*(n+2)-z*X) ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
        (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))) +
    thirdG2l a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
      (s/t-w^2-a*b) (-4*s/t) (24*s/t) =
       netG a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U t⁻¹ := by
  unfold RawAP.slopeG thirdG2l netG
  ring

end QSR.Integration.Ord.AxisField.Lower.RawAP
