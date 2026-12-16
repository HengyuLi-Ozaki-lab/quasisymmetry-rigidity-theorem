import Series31
import Contract31
import Apply31
import Angular31

/-! Closure of the filtration without a bound assumed on the fourth jet. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet JetWeight
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 1500000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (inc (curvature h)) (inc (shear h)))

theorem measured_fourth (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.W 3 (δ^[4] (inc (curvature h))) ∧ f.W 3 (δ^[4] (inc (shear h))) ∧
    f.W 3 (δ f.ell) := by
  have ha : (Lead.par m r).a ≠ 0 := m.a_ne
  obtain ⟨dr,dh⟩ := JetWeight.contract (c:=Lead.par m r) (r:=r) ha (rat_cg ha) (rat_cy ha)
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  exact angular_bound h r f rows mf (dr.track h f ds) (dh.track h f ds)

theorem measured_derivative (rows : FieldRows h r) (mf : MeasuredFiber h f)
    {n : ℕ} {x : K} (hx : f.W n x) : f.W (n+1) (δ x) := by
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  exact hx.rate ds (measured_fourth h r f rows mf).2.2

theorem measured_iterate (rows : FieldRows h r) (mf : MeasuredFiber h f)
    {n : ℕ} {x : K} (hx : f.W n x) (i : ℕ) : f.W (n+i) (δ^[i] x) := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact measured_derivative h r f rows mf ih

end QSR.Integration.Ord.AxisField
