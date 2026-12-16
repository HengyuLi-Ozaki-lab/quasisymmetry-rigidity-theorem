import NormalSeq34
import TailSeq34
import PureSeq34

/-! Actual quadratic positions to all arclength orders. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1900000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem quad_seq (rows : FieldRows h r) (mf : MeasuredFiber h f) : QuadSeq h r f := by
  obtain ⟨u0,u1,u2⟩ := normal_seq h r f rows mf
  obtain ⟨v0,v1⟩ := binormal_seq h r f rows mf u0 u1 u2
  exact ⟨u0,u1,u2,pure_seq h r f rows mf u1 v0,v0,v1⟩

end QSR.Integration.Ord.AxisField.Third
