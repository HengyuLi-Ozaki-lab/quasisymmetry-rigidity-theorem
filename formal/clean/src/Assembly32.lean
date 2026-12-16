import Leading32

/-! On one and the same mark, reduce the leading fourth-weight identity
to two cubic coefficient checks. The coefficient checks are hypotheses. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def multiplier := (fr h r).a^2 / (2*(k h)^6)

def CartesianTests : Prop :=
  f.W 2 (δ (δ (f.x*δ f.y-f.y*δ f.x))) ∧
  f.W 2 (primitiveX h r - multiplier h r * (δ f.x*δ (δ f.x) + δ f.y*δ (δ f.y)))

def PolarTests : Prop :=
  f.W 2 (δ f.ell + 2*f.s*f.ell/f.N) ∧
  f.W 2 (primitiveX h r + multiplier h r * f.polarT)

theorem multiplier_base : multiplier h r ∈ L h 0 ∧ multiplier h r ≠ 0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  have two : (2:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 2
  have a0 : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have km : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  exact ⟨div_mem (pow_mem a 2) (mul_mem two (pow_mem km 6)),
    div_ne_zero (pow_ne_zero 2 a0) (mul_ne_zero two_ne_zero (pow_ne_zero 6 (coeff h r).hk))⟩

theorem tests_iff (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    CartesianTests h r f ↔ PolarTests h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have c := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (multiplier_base h r).1
  exact and_congr (f.turn_test ds dl) (f.dot_test ds c)

theorem top_of_tests (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : PolarTests h r f) : f.TopDrop := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have h4 := fourth_bounds h r f rows mf
  obtain ⟨mem,nz⟩ := multiplier_base h r
  exact f.polar_drop ds h4.angular mem nz h4.derivative tests.1 tests.2

theorem cases_of_tests (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (alts : Alternatives h f) (tests : CartesianTests h r f) (faces : FacesOnly h f) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ f.ell ∈ L h 2 ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬BaseIndependent h ∧ (Algebra.trdeg ℂ (intrinsic h) = 1 ∨
        Algebra.trdeg ℂ (intrinsic h) = 2 ∨ Algebra.trdeg ℂ (intrinsic h) = 3))) :=
  cases_of_drop h f rows mf alts (top_of_tests h r f rows mf
    ((tests_iff h r f rows mf).mp tests)) faces

end QSR.Integration.Ord.AxisField.Third
