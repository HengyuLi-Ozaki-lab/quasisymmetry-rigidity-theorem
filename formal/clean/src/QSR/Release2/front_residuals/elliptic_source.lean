import QSR.Release2.front_residuals.box_labels
import QSR.Release2.front_residuals.velocity_high_germs

/-! First SliceSources row on the actual shared physical tests and actual tagged box. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontInvariant QSR.FrontPeriodic QSR.FrontCarleman
open QSR.FrontCarleman.Smooth QSR.FrontCutoff QSR.FrontVelocity
open Set Filter Metric Matrix
open scoped Topology ContDiff Interval

theorem common_elliptic_source {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
    {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F}
    {a o : V} (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {sign ε cap : ℝ} (G : CommonBox Ω B p ψ y r H F sign ε cap) (band : G.b<f.b/2)
    (unit : |sign|=1) (ep : 0<ε) {α : ℝ}
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (orient : ∀ s∈Icc (-G.b) G.b, |ψ y+s-α|-|ψ y-α|=sign*s)
    {h : ℝ} {hp : 0<h} (w : PhysicalTests f G.O G.D (2*G.b) α h hp) :
    ∃ k≥1, ∃ M≥0, ∀ e : Smooth,
      (∀ x∈G.compactImage,tagPhase G.lam ε G.R G.L x≤edgeWeight G.lam ε h → M≤(e x)^2) →
      ∀ τ : ℝ, ∀ l∈Icc G.D.l₀ G.D.l₁,
        G.D.slice (layerDensity τ (tagPhase G.lam ε G.R G.L) w.field lapSq) l≤
        k*G.D.slice (lowerDensity τ (tagPhase G.lam ε G.R G.L) w.field w.speed+
          density τ (tagPhase G.lam ε G.R G.L) (FrontCarleman.square e)) l := by
  let phaseAt := fun l s => Real.exp (-G.lam*(sign*s+ε*l^2))
  have lab : Icc G.D.l₀ G.D.l₁⊆Icc (-G.b) G.b := by rw [G.lengths.1,G.lengths.2.1]
  have rad : Icc G.D.r₀ G.D.r₁⊆Icc (-G.b) G.b := by rw [G.lengths.2.2.1,G.lengths.2.2.2]
  let small := ch.restrict_radius (s:=2*G.b) (by linarith [G.pos]) G.original
  have wide : G.b<f.b := band.trans (half_lt_self f.bp)
  obtain ⟨k,kp,M,mp,due⟩ := elliptic_first_source f dom eq qs G.pos band G.D G.period lab rad
    (fun _ hl _ hs _ ht => (G.labels ch qs (lab hl) (rad hs) ht).1) (tagPhase G.lam ε G.R G.L) phaseAt
    (fun _ hl _ hs _ ht => (G.labels ch qs (lab hl) (rad hs) ht).2.2.2.2) w.field w.speed (edgeWeight G.lam ε h)
    (fun l hl s hs hi t ht => by
      have disk := G.label_disk (lab hl) (rad hs)
      have source : (s,l)∈ball (0:ℝ×ℝ) (2*G.b) := closedBall_subset_ball (by linarith [G.pos]) disk
      have data : (s,l)∈ball (0:ℝ×ℝ) f.b := closedBall_subset_ball wide disk
      have high := w.high_germs small dom eq qs covered (q:=(t,s,l)) source data unit G.lp ep (orient s (rad hs)) hi
      rw [(G.labels ch qs (lab hl) (rad hs) ht).1]
      exact ⟨high.1,high.2.self_of_nhds⟩)
  refine ⟨k,kp,M,mp,fun e bound => due e (fun l hl s hs hit t ht => ?_)⟩
  exact bound _ (G.mem_compact_image (lab hl) (rad hs) ht) (((G.labels ch qs (lab hl) (rad hs) ht).2.2.2.2).trans_le hit)

#print axioms common_elliptic_source
end QSR.FrontResidual
