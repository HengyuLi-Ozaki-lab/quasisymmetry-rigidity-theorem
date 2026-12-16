import Witness166
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAQ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]

noncomputable def constC (a b lam r6 r7 r8 w : F) :=
  a*b*(b*lam+2*r6-9)-4*b^2*r8+(b*lam-4*r6+2*b*r8/a)*w^2-6*b*r7*w

noncomputable def constD (a b s lam r6 r7 r8 w : F) :=
   2*s*(b*lam-4*r6+2*b*r8/a)+(6*s*r7/a-2*lam^2)*w


noncomputable def f (n t w L J H A C D : F) :=
  -6144*A*n^3 - 25344*A*n^2 + 4608*A*n + 1024*C*n^3 + 2304*C*n^2 - 6912*D*n^2/t + 9216*H^2*n^2 - 18432*H^2*n + 512*H*n^3*t + 2304*H*n^2*t + 32256*H*n^2*w - 18944*H*n*t - 64512*H*n*w + 512*J*n^3*t + 2304*J*n^2*t - 8704*J*n^2*w - 512*J*n*t + 2048*L*n^4*t + 31744*L*n^3*t + 69632*L*n^3*w - 74496*L*n^2*t - 168960*L*n^2*w + 81408*L*n*t + 64*n^3*t^2 + 1856*n^3*t*w - 768*n^3*w^2 - 416*n^2*t^2 + 9216*n^2*t*w + 134016*n^2*w^2 - 5760*n*t^2 - 70144*n*t*w - 258816*n*w^2 - 1792*t^2 - 23424*t*w

end QSR.Integration.Ord.AxisField.Lower.FourthAQ
