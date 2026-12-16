import QSR.Release2.front_residuals.velocity_high_germs
import QSR.Release2.front_residuals.velocity_high
import QSR.Release2.front_residuals.common_box

/-! Choose one cutoff inside a previously fixed common box. Both source rows
can consume the physical equalities throughout its true high-weight region. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontBox QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport QSR.FrontResidual
open Filter Function Set Metric Matrix
open scoped Topology ContDiff

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

theorem common_box_tests (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {sign ε cap α : ℝ} (box : CommonBox Ω B p ψ y r H F sign ε cap)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0) :
    ∃ h : ℝ,∃ hp : 0<h,h<box.b/4 ∧ Nonempty (PhysicalTests f box.O box.D (2*box.b) α h hp) := by
  let sp : 0<2*box.b := mul_pos (by norm_num) box.pos
  let small := ch.restrict_radius sp box.original
  have hh : 2*box.b/2=box.b := by ring
  obtain ⟨d,dp,assign⟩ := shared_physical_tests f small dom eq qs α covered box.D box.period
    (by simpa only [hh] using box.lengths.1) (by simpa only [hh] using box.lengths.2.1) (by simpa only [hh] using box.lengths.2.2.1) (by simpa only [hh] using box.lengths.2.2.2)
    (by simpa only [hh] using box.germ) box.op box.core
  let h := min d box.b/8
  have hp : 0<h := div_pos (lt_min dp box.pos) (by norm_num)
  have hd : 2*h<d := by dsimp [h]; linarith [min_le_left d box.b]
  exact ⟨h,hp,by dsimp [h]; linarith [min_le_right d box.b,box.pos],assign h hp hd⟩

theorem PhysicalTests.common_high_germs {f : PhysicalFamily ch a o} {sign ε cap α h hp : _}
    (box : CommonBox Ω B p ψ y r H F sign ε cap) (w : PhysicalTests f box.O box.D (2*box.b) α h hp)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (bc : box.b<f.b) (unit : |sign|=1) (ep : 0<ε)
    (orient : ∀ v : ℝ, |v|≤box.b → |ψ y+v-α|-|ψ y-α|=sign*v)
    {q : Param} (hq : q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) box.b)
    (high : edgeWeight box.lam ε h<tagPhase box.lam ε box.R box.L (periodicPosition F H q)) :
    (∀ i,(w.field i).value=ᶠ[𝓝 (periodicPosition F H q)] fun x => corrected (K a o) B p x i) ∧
      w.speed.value ∘ periodicPosition F H=ᶠ[𝓝 q] velocity f := by
  have small := ch.restrict_radius (mul_pos (by norm_num : (0:ℝ)<2) box.pos) box.original
  obtain ⟨_,rl,bl⟩ := box.positions q hq
  have dist := hq.2
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at dist
  apply w.high_germs small dom eq qs covered (closedBall_subset_ball (by linarith [box.pos]) hq.2)
    (closedBall_subset_ball bc hq.2) unit box.lp ep (orient _ dist.1)
  simpa only [tagPhase,expScale,add_val,cn_val,mul_val,square,rl,bl,pow_two] using high

#print axioms common_box_tests
#print axioms PhysicalTests.common_high_germs
end QSR.FrontVelocity
