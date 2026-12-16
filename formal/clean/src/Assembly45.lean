import Height45

/-! An angular pole is possible only in dimension six.
The radial equation alone already forces this dichotomy. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1900000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem measured_outside (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (out : f.m ∉ f.radialField) :
    BaseIndependent h ∧ Algebra.trdeg ℂ f.radialField = 5 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨hu,hv,_⟩ := uv_base h r
  have an : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  exact f.outside_five hu hv (div_ne_zero an
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (coeff h r).hk)))
    (measured_radial_test h r f rows mf) out

theorem dependent_radial (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (dep : ¬ BaseIndependent h) : f.m ∈ f.radialField ∧ intrinsic h = f.radialField ∧
    L h 2 = f.radialField ∧ OverRadial h f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have rat : f.m ∈ f.radialField := by
    by_contra out
    exact dep (measured_outside h r f rows mf out).1
  obtain ⟨a,b⟩ := f.stable_radial mf.2.2.2.2.2.2.1 rat
  exact ⟨rat,a,b,of_radial h f (measured_extension h r f rows mf)
    (isAlgebraic_algebraMap (A:=K) (⟨_,rat⟩ : f.radialField))⟩

theorem pole_dimension (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (pole : AngularPole h f) : BaseIndependent h ∧ Algebra.trdeg ℂ f.radialField = 5 ∧
    Algebra.trdeg ℂ (intrinsic h) = 6 ∧ AlgebraicIndependent ℂ f.second_tuple := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have tr := (angular_iff h f (measured_scaled h r f rows mf)).mpr pole
  have out : f.m ∉ f.radialField :=
    fun hx => tr (isAlgebraic_algebraMap (A:=K) (⟨_,hx⟩ : f.radialField))
  obtain ⟨base,five⟩ := measured_outside h r f rows mf out
  obtain ⟨six,ind⟩ := f.height_six five tr
  exact ⟨base,five,(measured_extension h r f rows mf).same.trans six,ind⟩

theorem angular_iff_six (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    AngularPole h f ↔ Algebra.trdeg ℂ (intrinsic h) = 6 := by
  refine ⟨fun p => (pole_dimension h r f rows mf p).2.2.1,?_⟩
  intro eq
  refine (measured_slope_cases h r f rows mf).resolve_right ?_
  intro low
  have bad := low.five
  rw [eq] at bad
  norm_num at bad

end QSR.Integration.Ord.AxisField
