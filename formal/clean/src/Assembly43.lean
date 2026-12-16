import Read43
import LRate43
import LBase43

/-! The radial coefficient is measured. Only the angular coefficient
and the primitive coefficient remain in the four-term test. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem measured_radial_test (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    RadialTest h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have an : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  exact f.radial_read (uv_base h r).2.2 an (coeff h r).hk ds
    (measured_polar_tests h r f rows mf).1 (total_base h r f mf) (total_rate h r f rows mf)

theorem cubic_of_two (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (an : AngleTest h r f) (pr : PrimitiveTest h r f) : CubicAtPole h r f :=
  cubic_of_three h r f rows mf (measured_radial_test h r f rows mf) an pr

theorem degree_of_two (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (an : AngleTest h r f) (pr : PrimitiveTest h r f) : OverRadial h f :=
  measured_radial_degree h r f rows mf (cubic_of_two h r f rows mf an pr)

end QSR.Integration.Ord.AxisField.Third
