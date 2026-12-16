import ToTests33
import Slope33
import Radial33

/-! All changes of coordinates here are the measured ones. Only the four
component estimates remain as premises of the top-weight implication. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2100000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem jet_radial (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r
    let Z := Ylead h r
    f.W 1 (f.x*X 2+f.y*Z 2+((X 1)^2+(Z 1)^2)) ∧
    f.W 2 (f.x*X 3+f.y*Z 3+3*(X 1*X 2+Z 1*Z 2)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  exact ⟨f.radial_second hx hy ds,f.radial_third hx hy ds dl⟩

theorem split_iff_jet (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    SplitTests h r f ↔ JetTests h r f := by
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have hs := f.radial_first hx hy
  have x := f.xy_mem.1
  have y := f.xy_mem.2
  obtain ⟨g0,_,b0,_⟩ := scales h r
  have step := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide)
  have G := step g0
  have B0 := step b0
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have six : (6:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 6
  have first := (Fiber.Sym.left x (hy 1)).sub (Fiber.Sym.left y (hx 1))
  have third := (((Fiber.Sym.left x (hy 2)).sub (Fiber.Sym.left y (hx 2))).add
    ((hx 0).mul (hy 1))).sub ((hy 0).mul (hx 1))
  have second := (((hx 0).mul (hx 0)).add ((hy 0).mul (hy 0))).add ((hs.mul (hy 0)).div two)
  have last := (Fiber.Sym.left six (((hx 0).mul (hx 1)).add ((hy 0).mul (hy 1)))).sub
    ((hs.mul (hy 1)).div two)
  unfold SplitTests JetTests
  dsimp only
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [f.area_second]
    exact (Fiber.Sym.left G first).test _
  · simp only [pow_two]
    exact (Fiber.Sym.left B0 second).test _
  · rw [f.area_third]
    exact (Fiber.Sym.left G third).test _
  · exact (Fiber.Sym.left B0 last).test _

theorem jet_cartesian (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : JetTests h r f) : CartesianTests h r f :=
  split_cartesian h r f rows mf ((split_iff_jet h r f rows mf).mpr tests)

theorem jet_top (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : JetTests h r f) : f.TopDrop :=
  top_of_tests h r f rows mf ((tests_iff h r f rows mf).mp (jet_cartesian h r f rows mf tests))

end QSR.Integration.Ord.AxisField.Third
