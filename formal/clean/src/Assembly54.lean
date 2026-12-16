import Physical54
import Coeff54

/-! The remaining identity uses no pole, chart, degree condition or field equations.
Its proof must compare the unscaled expressions for free derivatives. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining)

noncomputable def tailCoefficients (n : ℕ) : K :=
  (rawCoeff (parameter54 h r) n : Coefficients h)

noncomputable def velocityPolynomial : K :=
  velocityHead h + velocityTail h (tailCoefficients h r)

def ProjectionIdentity : Prop :=
  projectionH h r = velocityPolynomial h r

theorem polynomial_nonzero (rows : FieldRows h r) (branch : VelocityThree h) :
    velocityPolynomial h r ≠ 0 :=
  main_nonzero h r rows branch _ (fun n => (rawCoeff (parameter54 h r) n).property)

theorem no_velocity_of_identity (rows : FieldRows h r) (identity : ProjectionIdentity h r) :
    ¬ VelocityThree h := by
  intro branch
  exact polynomial_nonzero h r rows branch ((Eq.symm identity).trans (projection_zero h r rows))

theorem curvature_of_identity (rows : FieldRows h r) (identity : ProjectionIdentity h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : CurvatureThree h := by
  exact (three_places h r f rows mf rank).2.resolve_right (no_velocity_of_identity h r rows identity)

end QSR.Integration.Ord.AxisField.Lower
