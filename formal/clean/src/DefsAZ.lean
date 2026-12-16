import DefsAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ThirdAZ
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
noncomputable def md3 (d2mu a2 mu d1m x m d M3 : F) :=
  d2mu-a2*mu+d1m-2*x*m+d+6*M3
noncomputable def q3 (H3 md3 n M3 : F) :=
  (H3+md3+(n+4)*M3)/2
noncomputable def b3 (G3 b2 a2 x mu y m M3 h0 f H3 n q3 : F) :=
  (-G3+(12*b2-58*a2+18*x^2)*mu+(12*y-58*x)*m-182*M3-
   6*a2*h0-6*x*f-40*H3+(6*n+56)*q3)/6

end QSR.Integration.Ord.AxisField.Lower.ThirdAZ
