import Diagram40
import Coeff40
import Balance40

/-! The single outstanding cubic coefficient for the vertical pole. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1950000

namespace Fiber
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem vertical_of_cubic (ds : f.W 1 (d f.s))
    (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    {U : F} (hu : U ∈ layer d k j 0) (un : U ≠ 0)
    (eq : f.VerticalCubic f.balance (f.verticalC U)) : f.VerticalRow :=
  f.rate_vertical ds hr (f.verticalC_mem hu)
    (mul_mem (layers_mono d k j (show 0 ≤ 1 by decide) hu) (pow_mem f.Nz_mem.1 4))
    (mul_ne_zero un (pow_ne_zero 4 f.N_ne)) (f.balance_decomp ds hr)
    (f.verticalC_rate hu) eq

end Fiber

namespace Third
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def CubicAtPole : Prop :=
  f.VerticalCubic f.balance (f.verticalC ((fr h r).a/(8*k h^2)))

theorem measured_vertical_row (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (test : CubicAtPole h r f) : f.VerticalRow := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have ang := (measured_polar_tests h r f rows mf).1
  have a : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  have k0 : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have eight : (8:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 8
  have an : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  exact f.vertical_of_cubic ds ang (div_mem a (mul_mem eight (pow_mem k0 2)))
    (div_ne_zero an (mul_ne_zero (by norm_num) (pow_ne_zero 2 (coeff h r).hk))) test

theorem measured_radial_degree (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (test : CubicAtPole h r f) : OverRadial h f :=
  measured_vertical_bound h r f rows mf (measured_vertical_row h r f rows mf test)

theorem angular_obstruction (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (pole : AngularPole h f) : ¬ CubicAtPole h r f :=
  fun test => AngularPole.no_row h f pole (measured_vertical_row h r f rows mf test)

end Third
end QSR.Integration.Ord.AxisField
