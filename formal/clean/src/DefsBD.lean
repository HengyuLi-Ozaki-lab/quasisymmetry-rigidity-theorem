import DefsAV
import RestBAR
import RestQAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ExtraBD
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV



variable {F : Type} [_root_.Field F]

noncomputable def rB (z ξ x y a2 b2 : F) : F :=
  -4*x^3*z - 80*x^3 + 16*x^2*y - 4*x^2*z^3*ξ + 8*x^2*z^2*ξ - 4*x*y*z^2*ξ
    + (8*x*z^2 + 80*x*z + 224*x - 4*y*z - 72*y + 16*z^3*ξ + 80*z^2*ξ)*a2
    + (-4*x*z - 72*x + 16*y - 4*z^3*ξ + 8*z^2*ξ)*b2

noncomputable def rQ (z ξ x y a2 b2 : F) : F :=
  8*x^3 - 4*x^2*z^2*ξ
    + (8*x*z - 64*x + 16*y + 16*z^2*ξ)*a2
    + (16*x - 4*z^2*ξ)*b2

noncomputable def balance (η z U Z : F) : F :=
  (Bx z*U+By z*(Z+4*U))/(16*η)

end QSR.Integration.Ord.AxisField.Lower.ExtraBD
