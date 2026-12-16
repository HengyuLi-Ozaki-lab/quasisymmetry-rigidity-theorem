import ModelAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationAV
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
open TestAL JointAR RawAP

variable {F : Type} [_root_.Field F]

noncomputable def force (n t w ξ L : F) :=
  t*((41-16*n)*(19*(4*n^2*ξ+16*n*L-(1+2/n)*t+10*w)-16*n*w)-9*n*(n+1)*w)/(152*n^3)

noncomputable def factorK (n t w ξ L : F) :=
  2*force n t w ξ L+t*(16*(19*(4*n^2*ξ+16*n*L-(1+2/n)*t+10*w)-16*n*w)+9*n*w)/(152*n^2)

noncomputable def slopeX (n t w ξ zn tn wn ξn ln : F) :=
  (-48*ln-tn+13*wn+(3*tn-30*wn)/n-(3*t-30*w)*zn/n^2+4*tn/n^2-8*t*zn/n^3)/2
    -6*(zn*ξ+n*ξn)

noncomputable def moveR (n ξ zn pm : F) := -2*ξ*zn/n-pm/(4*n^2)

noncomputable def dx (n t w ξ L J H A C D : F) :=
  let x := leadX n t w ξ L J
  let zn := corrZ n t w ξ L
  slopeX n t w ξ zn (-x*t) (corrW t w L A)
    (moveR n ξ zn (resP n t w ξ L J H A C D)) (2*x*L)

end QSR.Integration.Ord.AxisField.Lower.StationAV
