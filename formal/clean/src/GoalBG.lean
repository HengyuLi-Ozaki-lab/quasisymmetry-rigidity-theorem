import EntryBB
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

noncomputable def RefinedBG (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let r := originX h
  let A := (originA h s/(algebraMap ℂ K s))/r^2
  let y := originE h s/r
  let z := shift h s/r^2
  let ε := y-4+16*A-32*r*A
  let ζ := z-8*A+r*(16*A^2+40*A*(1-4*A)*W h/((X h)⁻¹*k h^2))
  Reduces O A (1/4) ∧ ε/r^2∈O ∧ ζ/r^2∈O

end QSR.Integration.Ord.AxisField.Lower.OriginAS
