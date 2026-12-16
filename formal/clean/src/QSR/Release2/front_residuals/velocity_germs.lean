import QSR.Release2.front_residuals.velocity_tuple

/-! Transfer common label germs into all three physical Cartesian variables. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontBox QSR.FrontVolume QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport
open Filter Function Set Metric
open scoped Topology ContDiff

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J J' : Set ℝ} {r s : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

theorem physical_chart_nhds (small : ActualChart Ω B u p ψ y J' s H F) (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {q : Param} (hw : q.2∈ball (0:ℝ×ℝ) s) :
    map (periodicPosition F H) (𝓝 q)=𝓝 (periodicPosition F H q) := by
  have sm := (small.periodic_fields dom eq qs (q:=q) hw).2.1
  obtain ⟨L,he⟩ := (actual_rotation_components (a:=0) (o:=0) dom eq qs small (q:=q) hw).1
  have de : HasFDerivAt (periodicPosition F H) (L : Param→L[ℝ] V) q :=
    he ▸ (sm.differentiableAt (by simp)).hasFDerivAt
  exact (sm.hasStrictFDerivAt' de (by simp)).map_nhds_eq_of_equiv

theorem PhysicalTests.cartesian_germ {f : PhysicalFamily ch a o} {O D α h hp}
    (w : PhysicalTests f O D s α h hp) (small : ActualChart Ω B u p ψ y J' s H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {q : Param} (hw : q.2∈ball (0:ℝ×ℝ) s) (i : Fin 3) :
    (w.field i).value =ᶠ[𝓝 (periodicPosition F H q)] fun x =>
      tagBump h hp (ψ x-ψ y,totalPressure p B x-totalPressure p B y)*corrected (K a o) B p x i := by
  rw [←physical_chart_nhds small dom eq qs hw]
  change ∀ᶠ z in 𝓝 q, w.field i (periodicPosition F H z)=_
  filter_upwards [w.fieldGerm q hw i,continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hw)] with z e inz
  rw [(small.periodic_fields dom eq qs (q:=z) inz).2.2.1]
  exact e

theorem PhysicalTests.core_field_germ {f : PhysicalFamily ch a o} {O D α h hp}
    (w : PhysicalTests f O D s α h hp) (small : ActualChart Ω B u p ψ y J' s H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {q : Param} (hw : q.2∈ball (0:ℝ×ℝ) s) (core : q.2∈ball (0:ℝ×ℝ) h) (i : Fin 3) :
    (w.field i).value =ᶠ[𝓝 (periodicPosition F H q)] fun x => corrected (K a o) B p x i := by
  rw [←physical_chart_nhds small dom eq qs hw]
  change ∀ᶠ z in 𝓝 q, w.field i (periodicPosition F H z)=_
  filter_upwards [w.fieldGerm q hw i,continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds core)] with z e inCore
  exact e.trans (by rw [(tagBump h hp).one_of_mem_closedBall (ball_subset_closedBall inCore),one_mul]; rfl)

#print axioms physical_chart_nhds
#print axioms PhysicalTests.cartesian_germ
#print axioms PhysicalTests.core_field_germ
end QSR.FrontVelocity
