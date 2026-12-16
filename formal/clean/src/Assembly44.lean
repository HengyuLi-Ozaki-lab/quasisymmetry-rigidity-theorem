import Angle44
import Primitive44

/-! Exact identification of the two remaining tests in terms of the
undifferentiated part and the primitive of the cubic chart. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem cubic_of_sources (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (ys : YSource h r f) (ms : MSource h r f) : CubicAtPole h r f :=
  cubic_of_two h r f rows mf (angle_of_source h r f rows mf ys) (primitive_of_source h r f rows mf ms)

theorem degree_of_sources (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (ys : YSource h r f) (ms : MSource h r f) : OverRadial h f :=
  measured_radial_degree h r f rows mf (cubic_of_sources h r f rows mf ys ms)

end QSR.Integration.Ord.AxisField.Third
