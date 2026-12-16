import AssemblyW1d
import BridgeLogW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

/-- The velocity clock controls every intrinsic logarithmic derivative.
No integrality of U or its scaled derivative is required. -/
theorem tangentLogW1e (clock : ClockW1c h) {O : ValuationSubring K}
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O) :
    LogW1e h O (k h*(δ (k h))⁻¹) := by
  intro z hz
  have t := O.toSubring.mul_mem (inc _ (positions_mem h).1) ((clock O inc out).1 z hz)
  rwa [← mul_div_assoc,← mul_assoc] at t

end QSR.Integration.Ord.AxisField.Lower
