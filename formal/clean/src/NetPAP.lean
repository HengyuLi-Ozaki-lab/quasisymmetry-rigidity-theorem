import LinPAP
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

noncomputable def netP (a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U T : F) :=
  -8*M*s*t*w*z + 8*M*t*z^2 - 8*T*a^2*s*t^2 - 16*T*n*s^2*t*z + 16*T*s^2*t*z + 128*X*a^2*s + 8*X*n*s*t*w*z - 24*X*n*t*z^2 - 16*X*s*t*w*z - 16*X*t*z^2 - 8*Y*a^2*s + 8*Y*s*t*w*z - 8*Y*t*z^2 + 2*a^3*b^2*lam*t^2 + 4*a^3*b*r6*t^2 - 8*a^3*b*t^2 - 8*a^2*b^2*r8*t^2 + 4*a^2*b*lam*s*t + 2*a^2*b*lam*t^2*w^2 - 12*a^2*b*r7*t^2*w - 4*a^2*lam^2*t*w + 24*a^2*n*z - 16*a^2*r6*s*t - 8*a^2*r6*t^2*w^2 + 24*a^2*s*t + 168*a^2*s*w - 8*a^2*t^2*w^2 - 16*a^2*z + 16*a*b*n*s*t*z + 8*a*b*r8*s*t + 4*a*b*r8*t^2*w^2 + 20*a*b*s*t*z + 12*a*r7*s*t*w - 16*n^3*t*ξ*z^2 - 4*n^2*s*t*w*ξ*z - 96*n^2*t*ξ*z^2 - 4*n*s*t*w^2*z - 40*n*s*t*w*ξ*z + 20*n*t*w*z^2 - 40*s*t*w^2*z + 44*t*w*z^2

theorem expandP (a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U : F) :
    2*RawAP.slopeP a b lam w t r5 r6 r7 r8 s z n X (Y-8*X) (Q-14*Y+72*X)
        (-n*ξ*z) ((-n*ξ*z)*(n+2)-z*X) ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
        (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))) +
    thirdP2l a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
      (s/t-w^2-a*b) (-4*s/t) (24*s/t) =
       netP a b lam w t r5 r6 r7 r8 s z n ξ X Y Q M U t⁻¹ := by
  unfold RawAP.slopeP thirdP2l netP
  ring

end QSR.Integration.Ord.AxisField.Lower.RawAP
