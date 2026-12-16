import Terms33

/-! Recover the Cartesian tests using just the low-weight coefficient
comparisons. Y3=0 is used in both steps but its primitive Y is retained. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1600000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem split_cartesian (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : SplitTests h r f) : CartesianTests h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨a,b,c,e⟩ := tests
  obtain ⟨hg,gn,hb,scale⟩ := scales h r
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have row := (cubic_rows h rows).2.2
  have wy := (bounds h r f rows mf).2.2.2
  have id : primitiveX h r =
      δ (Cubic.M (fr h r) (p h r)) + erest h r := by
    rw [primitiveX,erest,add_sub_assoc]
  constructor
  · exact f.split_area ds dl hg gn row a c
  · rw [id, scale]
    exact f.split_dot ds dl hb wy row b e

end QSR.Integration.Ord.AxisField.Third
