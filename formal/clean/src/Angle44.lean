import Source44
import AngleAux44

/-! The measured angular test and the combined area source are equivalent. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem source_iff_angle (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    YSource h r f ↔ AngleTest h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  obtain ⟨hu,hv,_⟩ := uv_base h r
  obtain ⟨hg,gn,_⟩ := scales h r
  exact f.area_source_iff hu hv hg gn (cubic_rows h rows).2.2 ds
    (measured_polar_tests h r f rows mf).1 (measured_radial_test h r f rows mf)

theorem angle_of_source (rows : FieldRows h r) (mf : MeasuredFiber h f) (ys : YSource h r f) :
    AngleTest h r f := (source_iff_angle h r f rows mf).mp ys

end QSR.Integration.Ord.AxisField.Third
