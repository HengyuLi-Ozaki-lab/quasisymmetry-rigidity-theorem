import Low37

/-! The scaled top equation at every valuation over the first layer.
No condition on the lower boundary jets is imposed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet IsLocalRing
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable (f : Fiber δ (inc (curvature h)) (inc (shear h)))

def ScaledBounds : Prop :=
  ∀ (O : ValuationSubring K) (EV : ∀ x ∈ L h 1, x ∈ O) (c : Scale O f.s f.m),
    f.Polar c ∧ ∃ l w : O, (l : K) = (c.e : K)^2 * f.ell ∧
      (w : K) = (c.e : K)^2 * δ f.s ∧ residue O w = 0 ∧
      residue O l * ((reduceBase EV ⟨f.N,f.Nz_mem.1⟩)^2*residue O l + (residue O c.s)^2) = 0

theorem scaled_bounds (top : f.TopDrop) (rate : RadialBound h f) : ScaledBounds h f := by
  intro O EV c
  have pol : f.Polar c := ⟨top.monic EV c,f.scaled_small c (rate O EV c)⟩
  obtain ⟨l,w,hl,hw,hw0⟩ := f.polar_lift pol
  exact ⟨pol,l,w,hl,hw,hw0,top.res EV c hl⟩

namespace Third

theorem measured_cartesian (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    CartesianTests h r f :=
  jet_cartesian h r f rows mf (measured_jet h r f rows mf)

theorem measured_polar_tests (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    PolarTests h r f :=
  (tests_iff h r f rows mf).mp (measured_cartesian h r f rows mf)

theorem measured_scaled (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    ScaledBounds h f :=
  scaled_bounds h f (measured_top h r f rows mf)
    (measured_radial h (Lead.identify h r)
      (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf)

end Third
end QSR.Integration.Ord.AxisField
