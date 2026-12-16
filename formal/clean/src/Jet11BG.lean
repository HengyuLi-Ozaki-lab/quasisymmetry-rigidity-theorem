import GoalBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}


noncomputable def Jet11BG (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let r := originX h
  let A := (originA h s/(algebraMap ℂ K s))/r^2
  let q := D ((X h)⁻¹) (First2z.P h)-2*r
  (q/r^2+1+8*A-32*r*A^2)/r^2∈O

end QSR.Integration.Ord.AxisField.Lower.OriginAS
