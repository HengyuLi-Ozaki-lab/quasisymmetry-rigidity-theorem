import QSR.Release2.front_residuals.velocity_germs

/-! Cartesian equality and velocity equality over the whole strict high-weight set,
including the known side outside the unit plateau of the label cutoff. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontBox QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport
open Filter Function Set Metric Matrix
open scoped Topology ContDiff
open private original_known innerLabels from QSR.Release2.front_residuals.velocity_tuple

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J J' : Set ℝ} {r s : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

theorem PhysicalTests.high_germs {f : PhysicalFamily ch a o} {O D α h hp}
    (w : PhysicalTests f O D s α h hp) (small : ActualChart Ω B u p ψ y J' s H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {q : Param} (hw : q.2∈ball (0:ℝ×ℝ) s) (data : q.2∈ball (0:ℝ×ℝ) f.b)
    {sign lam ε : ℝ} (unit : |sign|=1) (lp : 0<lam) (ep : 0<ε)
    (orient : |ψ y+q.2.1-α|-|ψ y-α|=sign*q.2.1)
    (high : edgeWeight lam ε h<Real.exp (-lam*(sign*q.2.1+ε*q.2.2^2))) :
    (∀ i,(w.field i).value=ᶠ[𝓝 (periodicPosition F H q)] fun x => corrected (K a o) B p x i) ∧
      w.speed.value ∘ periodicPosition F H=ᶠ[𝓝 q] velocity f := by
  by_cases side : sign*q.2.1<0
  · have ins : |ψ y+q.2.1-α| < |ψ y-α| := by linarith
    have ci : Continuous (fun z : Param => |ψ y+z.2.1-α|) :=
      ((continuous_const.add (continuous_fst.comp continuous_snd)).sub continuous_const).abs
    have known := ci.continuousAt.eventually (isOpen_Iio.mem_nhds ins)
    have ds := continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds data)
    have chart := continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hw)
    have both : ∀ᶠ z : Param in 𝓝 q, velocity f z=0 ∧ corrected (K a o) B p (periodicPosition F H z)=0 := by
      filter_upwards [known,ds,chart] with z hz dd hh
      obtain ⟨hl,hr⟩ := innerLabels dd (totalPressure p B y) (ψ y)
      have e := congrArg Prod.fst (small.periodic_fields dom eq qs (q:=z) hh).2.2.1
      change ψ (periodicPosition F H z)-ψ y=z.2.1 at e
      have fl : ψ (periodicPosition F H z)=ψ y+z.2.1 := by linarith
      exact ⟨physical_velocity_known f dom eq qs α covered hl hr hz z.1,
        original_known f α covered z dd (fl.symm ▸ hz)⟩
    constructor
    · intro i
      rw [←physical_chart_nhds small dom eq qs hw]
      change ∀ᶠ z in 𝓝 q,w.field i (periodicPosition F H z)=_
      filter_upwards [both,w.fieldGerm q hw i] with z hz e
      change w.field i (periodicPosition F H z)=tagBump h hp z.2*corrected (K a o) B p (periodicPosition F H z) i at e
      rw [hz.2] at e ⊢
      simpa using e
    · filter_upwards [both,w.speedGerm q hw] with z hz e
      exact e.trans (by rw [hz.1,mul_zero])
  · have tag := high_weight_core lp ep hp (cn (sign*q.2.1)) (cn q.2.2) (x:=0)
      (by simpa only [tagPhase,expScale,add_val,cn_val,mul_val,square,pow_two] using high) (le_of_not_gt side)
    have tagged : (sign*q.2.1,q.2.2)∈ball (0:ℝ×ℝ) h := tag
    have inner : q.2∈ball (0:ℝ×ℝ) h := by
      simpa only [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,abs_mul,unit,one_mul] using tagged
    refine ⟨fun i => w.core_field_germ small dom eq qs hw inner i,?_⟩
    filter_upwards [w.speedGerm q hw,continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds inner)] with z e iz
    exact e.trans (by rw [(tagBump h hp).one_of_mem_closedBall (ball_subset_closedBall iz),one_mul])

#print axioms PhysicalTests.high_germs
end QSR.FrontVelocity
