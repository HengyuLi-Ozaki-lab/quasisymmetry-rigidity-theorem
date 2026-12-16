import Derive41
import XY41

/-! Four scalar tests on the one measured fiber. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1650000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def unitU := (fr h r).a/(8*k h^2)
def unitV := k h^4/(fr h r).a

def RadialTest : Prop := f.Cut 0 (δ f.s - f.D1 (unitU h r) (unitV h r)*f.m)
def AngleTest : Prop :=
  f.Cut 1 (δ f.ell+2*f.s*f.ell/f.N - f.R2 (unitU h r) (unitV h r)*f.m^2)
def PrimitiveTest : Prop :=
  f.Cut 1 (primitiveX h r/multiplier h r+f.polarT-
    f.E2 (unitU h r) (unitV h r) (fr h r).a*f.m^2)
def XRateTest : Prop :=
  f.Cut 2 (δ (primitiveX h r)/multiplier h r-f.P3 (unitU h r)*f.m^3)

theorem uv_base :
    unitU h r ∈ L h 0 ∧ unitV h r ∈ L h 0 ∧ (fr h r).a ∈ L h 0 := by
  have a : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  have k0 : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have eight : (8:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 8
  exact ⟨div_mem a (mul_mem eight (pow_mem k0 2)),div_mem (pow_mem k0 4) a,a⟩

theorem cubic_of_tests (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (rd : RadialTest h r f) (an : AngleTest h r f)
    (pr : PrimitiveTest h r f) (xr : XRateTest h r f) :
    CubicAtPole h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  obtain ⟨hr,t⟩ := measured_polar_tests h r f rows mf
  obtain ⟨hu,hv,ha⟩ := uv_base h r
  obtain ⟨hc,cn⟩ := multiplier_base h r
  exact f.lift_balance ds hr rd an (f.derive_cut ds hr hc cn hu hv ha t pr xr)

end QSR.Integration.Ord.AxisField.Third
