import Join42
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2250000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem cubic_of_three (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (rd : RadialTest h r f) (an : AngleTest h r f) (pr : PrimitiveTest h r f) :
    CubicAtPole h r f :=
  cubic_of_tests h r f rows mf rd an pr (measured_x_rate h r f rows mf)

end QSR.Integration.Ord.AxisField.Third
