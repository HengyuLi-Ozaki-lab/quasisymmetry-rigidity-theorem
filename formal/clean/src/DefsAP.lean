import Witness166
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

variable {F : Type} [_root_.Field F]

noncomputable def constC (a b lam r6 r7 r8 w : F) :=
  a*b*(b*lam+2*r6-9)-4*b^2*r8+(b*lam-4*r6+2*b*r8/a)*w^2-6*b*r7*w

noncomputable def constD (a b s lam r6 r7 r8 w : F) :=
   2*s*(b*lam-4*r6+2*b*r8/a)+(6*s*r7/a-2*lam^2)*w

noncomputable def resP (n t w ξ L J H A C D : F) :=
  -10*A - 112*J*L*n + 8*J*n*w - 6*J*t - 8*J*t/n - 1344*L^2*n - 464*L*n^2*ξ - L*n*t + 416*L*n*w + 42*L*t - 840*L*w + 16*L*t/n + n^2*t*ξ + 28*n^2*w*ξ + n*t*w - 10*n*t*ξ - 18*n*w^2 + n*(-3*A + C + D/t) - 5*t^2/4 + 21*t*w/2 - 24*t*ξ + 60*w^2 + 2*t^2/n - 39*t*w/(2*n) + 10*t^2/n^2 - 60*t*w/n^2 + 8*t^2/n^3

noncomputable def resH (n t w ξ L J H A C D : F) :=
  60*A + 96*J*L*n + 2*J*n*t - 76*J*n*w + 8*J*t + 120*J*w + 1152*L^2*n + 288*L*n^2*ξ - 98*L*n*t - 400*L*n*w + 36*L*t + 2160*L*w - 96*L*t/n + 4*n^2*t*ξ - 112*n^2*w*ξ + n*t^2/4 - 27*n*t*w/2 + 24*n*t*ξ + 156*n*w^2 + 360*n*w*ξ + n*(2*A - 2*C - 6*D/t) + t^2 + 31*t*w - 610*w^2 - 6*t^2/n - 61*t*w/n + 900*w^2/n - 8*t^2/n^2 - 120*t*w/n^2

noncomputable def resG (n t w ξ L J H A C D : F) :=
  -724*A - 288*H^2*n + 576*H^2 - 576*H*J*n + 1152*H*J - 6912*H*L*n + 13824*H*L - 1728*H*n^2*ξ - 72*H*n*t + 864*H*n*w + 3456*H*n*ξ + 864*H*t - 6048*H*w - 864*H*t/n + 8640*H*w/n - 1152*H*t/n^2 - 768*J^2*n - 8160*J*L*n - 2880*J*n^2*ξ - 468*J*n*t + 4760*J*n*w - 580*J*t - 10256*J*w + 272*J*t/n + 12672*L^2*n + 19552*L*n^2*ξ + 5758*L*n*t + 16032*L*n*w - 14060*L*t - 46032*L*w - 7008*L*t/n - 278*n^2*t*ξ + 8688*n^2*w*ξ - 48*n*t^2 + 1136*n*t*w - 2956*n*t*ξ - 7286*n*w^2 - 13488*n*w*ξ + n*(-86*A + 50*C + 274*D/t) - 389*t^2/2 - 339*t*w - 1488*t*ξ + 33160*w^2 + 552*t^2/n - 5559*t*w/n - 33720*w^2/n + 1212*t^2/n^2 + 776*t*w/n^2 + 496*t^2/n^3

end QSR.Integration.Ord.AxisField.Lower.RawAP
