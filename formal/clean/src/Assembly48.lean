import Geometry48
import HiddenCancel48
import Next48

/-! Two exact weight cancellations on the formal jet, together with a
separate condition on the measured rows. No added physical premise in
the exact negation equivalence of Assembly46. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1500000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem center_cases (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : CenterTests h f) :
    intrinsic h = L h 2 ∧ f.AlgebraicPair ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬ BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 3)) := by
  obtain ⟨pair,_,field⟩ := pair_of_center h r f rows mf tests
  refine ⟨field,pair,?_⟩
  by_cases free : BaseIndependent h
  · exact .inl ⟨free,four_of_pair h f free pair⟩
  · exact .inr ⟨free,(dependent_iff_three h r f rows mf).mp free⟩

end QSR.Integration.Ord.AxisField.Fast
