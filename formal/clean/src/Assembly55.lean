import Left55
import Right55
import Eval55
import Check55

/-! The first exclusion of the velocity alternative without a transfer premise.
The comparison itself does not require the field equations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2700000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)


theorem projection_identity : ProjectionIdentity h r := by
  unfold ProjectionIdentity
  exact (projection_code h r).trans
    ((Pack.check_equal h r left55 right55 polynomial_check55).trans (right55_eq h r).symm)

theorem no_velocity (rows : FieldRows h r) : ¬ VelocityThree h :=
  no_velocity_of_identity h r rows (projection_identity h r)

theorem curvature_three (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : CurvatureThree h :=
  curvature_of_identity h r rows (projection_identity h r) f mf rank

theorem measured_three (rows : m.CorrectRows r) :
    ¬ VelocityThree h ∧
    ∀ f, MeasuredFiber h f → Algebra.trdeg ℂ (intrinsic h) = 3 → CurvatureThree h := by
  have field := (rows_iff_field h r).mp rows
  exact ⟨no_velocity h r field, curvature_three h r field⟩

end QSR.Integration.Ord.AxisField.Lower
