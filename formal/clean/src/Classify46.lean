import Low46

/-! Dimensions and algebraic dependence on the same field and trajectory. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem four_first (free : BaseIndependent h) : Algebra.trdeg ℂ (L h 1) = 4 := by
  unfold L
  rw [first_layer]
  exact degree_equal (v:=first_tuple δ (k h) (j h)) free

theorem four_of_pair (free : BaseIndependent h) (pair : f.AlgebraicPair) :
    Algebra.trdeg ℂ (intrinsic h) = 4 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact (degree_stabilizes _ _ _ (f.acceleration_iff.mp pair)).trans (four_first h free)

theorem five_of_not_pair (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (bad : ¬ f.AlgebraicPair) : 5 ≤ Algebra.trdeg ℂ (intrinsic h) := by
  have free : BaseIndependent h := by
    by_contra dep
    exact bad (dependent_pair h r f rows mf dep)
  have old := four_first h free
  rw [(measured_extension h r f rows mf).same]
  have step {x : K} (xm : x ∈ L h 2) (tr : Transcendental (L h 1) x) :
      5 ≤ Algebra.trdeg ℂ (L h 2) := by
    have res := degree_step (show L h 1 ≤ L h 2 from layers_mono δ (k h) (j h) (by decide)) xm tr
    rw [old] at res
    norm_num at res
    exact res
  by_cases a : IsAlgebraic (L h 1) f.s
  · exact step f.sm_mem.2 (fun b => bad ⟨a,b⟩)
  · exact step f.sm_mem.1 a

theorem dependent_iff_three (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    ¬ BaseIndependent h ↔ Algebra.trdeg ℂ (intrinsic h) ≤ 3 := by
  constructor
  · exact fun dep => (dependent_closed h r f rows mf dep).2.2.2.2.2
  intro low free
  by_cases p : f.AlgebraicPair
  · rw [four_of_pair h f free p] at low
    norm_num at low
  · have c := (five_of_not_pair h r f rows mf p).trans low
    norm_num at c

theorem pair_iff_four (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.AlgebraicPair ↔ Algebra.trdeg ℂ (intrinsic h) ≤ 4 := by
  constructor
  · intro p
    by_cases a : BaseIndependent h
    · exact (four_of_pair h f a p).le
    exact ((dependent_iff_three h r f rows mf).mp a).trans (by norm_num)
  intro low
  by_contra bad
  have c := (five_of_not_pair h r f rows mf bad).trans low
  norm_num at c

structure DimensionTests : Prop where
  dependent : ¬ BaseIndependent h ↔ Algebra.trdeg ℂ (intrinsic h) ≤ 3
  pair : f.AlgebraicPair ↔ Algebra.trdeg ℂ (intrinsic h) ≤ 4
  angular : AngularPole h f ↔ Algebra.trdeg ℂ (intrinsic h) = 6
  low : ¬ BaseIndependent h → intrinsic h = L h 2 ∧ L h 2 = f.radialField
  high : AngularPole h f → AlgebraicIndependent ℂ f.second_tuple

theorem measured_dimensions (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    DimensionTests h f := by
  refine ⟨dependent_iff_three h r f rows mf,pair_iff_four h r f rows mf,
    angular_iff_six h r f rows mf,?_, fun pole => (pole_dimension h r f rows mf pole).2.2.2⟩
  intro dep
  obtain ⟨_,a,b,_⟩ := dependent_closed h r f rows mf dep
  exact ⟨a,b⟩

end QSR.Integration.Ord.AxisField
