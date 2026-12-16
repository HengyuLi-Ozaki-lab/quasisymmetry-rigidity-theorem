import Assembly51
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m)

noncomputable def speedBase : Subring K :=
  Subring.closure ((Coefficients h : Set K) ∪ {(X h)⁻¹})

noncomputable def speedRing : Subring K :=
  Subring.closure ((speedBase h : Set K) ∪ {accel h,(1-W h*(X h)⁻¹)⁻¹})

def RateInputs : Prop :=
  let t := (X h)⁻¹
  ∃ x y q : K, δ x + y = 0 ∧ q ∈ speedBase h ∧ t^4*y ∈ speedRing h ∧
    t^3*x = q + (8/algebraMap ℂ K (m.a:ℂ))*(1-W h*t)*accel h

end QSR.Integration.Ord.AxisField.Lower
