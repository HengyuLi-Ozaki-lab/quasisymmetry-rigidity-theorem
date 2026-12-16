import QSR.Release2.front_residuals.transport_slice
import QSR.Release2.front_residuals.transport_uniform
import QSR.Release2.front_residuals.box_labels
import QSR.Release2.front_residuals.velocity_high_germs
import QSR.Release2.front_residuals.restrict_box

/-! Actual second SliceSources row on the closed physical box, with a shared low-weight error. -/
noncomputable section
namespace QSR.FrontResidual.CommonBox
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FrontInvariant QSR.FrontCoordinates
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontCutoff QSR.FrontGreen QSR.FrontVelocity
open QSR.FrontPeriodic QSR.ProjectedTransport Set Filter Function Metric
open scoped Topology ContDiff Interval
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

private theorem e_le (g : Fin 3→Smooth) (v e : Smooth) (x : V) : e x^2≤physicalMass g v e x := by
  have pos := mass_nonneg g v (cn 0) x
  simp only [physicalMass,add_val,square,mul_val,cn_val,mul_zero,add_zero] at pos ⊢
  linarith only [pos]

/-- The source constant and the low-band amplitude bound are both chosen before e, τ
and the total-pressure slice. The bound on e is required only below the shared gap. -/
theorem actual_second_slice {sign ε cap : ℝ} (G : CommonBox Ω B p ψ y r H F sign ε cap)
    (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (unit : |sign|=1) (ep : 0<ε) (room : G.b<f.b/2)
    (orient : ∀ w∈Icc (-G.b) G.b, |ψ y+w-α|-|ψ y-α|=sign*w)
    {h : ℝ} {hp : 0<h} (size : 2*h≤G.b) (tests : PhysicalTests f G.O G.D (2*G.b) α h hp) :
    let P := tagPhase G.lam ε G.R G.L
    ∃ M≥0, ∃ K≥0, ∀ e : Smooth,
      (∀ x∈G.compactImage, P x≤edgeWeight G.lam ε h → M≤e x^2) →
      ∀ τ>0, ∀ l∈Icc G.D.l₀ G.D.l₁,
      G.D.slice (cn (τ^2)*density τ P (square tests.speed)) l ≤
        K*G.D.slice (lowerDensity τ P tests.field tests.speed+
          layerDensity τ P tests.field hessSq+density τ P (square e)) l := by
  intro P
  let E := periodicPosition F H
  let s₀ := ψ y
  let l₀ := totalPressure p B y
  let χ := labelCut h hp s₀ l₀
  let φ := labelPhase G.lam ε sign s₀ l₀
  have sb : sign≠0 := fun z => by simp [z] at unit
  have br : G.b<r := by linarith [G.original,G.pos]
  let small := ch.restrict_radius (show 0<2*G.b by linarith [G.pos]) G.original
  obtain ⟨M,hm,capS⟩ := compact_source_cap f dom eq qs hp G.b
  obtain ⟨_,K,kp,kest⟩ := f.tagged_transport_residual dom eq qs G.lp ε sb hp G.pos room size
  obtain ⟨C,cp,js⟩ := compact_radial_jet_comparison ch dom eq qs br
  refine ⟨M,hm,K*C,mul_nonneg kp (zero_le_one.trans cp),?_⟩
  intro e low τ ht l hl
  rw [G.lengths.1,G.lengths.2.1] at hl
  let lA := l₀+l
  let U := f.cartesianU dom eq qs lA
  let vel := (f.data lA).vel zero_lt_one
  have ic {w b : ℝ} (hw : w∈Icc (-G.b) G.b) : b+w∈Icc (b-G.b) (b+G.b) :=
    ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have inn {w b : ℝ} (hw : w∈Icc (-G.b) G.b) : b+w∈around b (f.b/2) :=
    ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have knownMap {w t : ℝ} (hw : w∈Icc (-G.b) G.b) (ht : t∈Icc (0:ℝ) 1) :
      boxPoint G.D l w t=E (t,w,l) ∧ P (boxPoint G.D l w t)=φ lA (s₀+w) := by
    obtain ⟨x,_,_,_,φx⟩ := G.labels ch qs hl hw ht
    exact ⟨x,φx.trans (by simp [φ,labelPhase,lA])⟩
  have ss {w t : ℝ} (hw : w∈Icc (-G.b) G.b) (ht : t∈Icc (0:ℝ) 1) :
      tests.speed (boxPoint G.D l w t)=χ lA (s₀+w)*vel (s₀+w,t) := by
    rw [(knownMap hw ht).1]
    have d := closedBall_subset_ball (show G.b<2*G.b by linarith [G.pos]) (G.label_disk hl hw)
    have val := (tests.speedGerm (t,w,l) d).self_of_nhds
    simpa only [comp_apply,velocity,χ,labelCut,lA,add_sub_cancel_left] using val
  apply physical_second_row G.D G.pos G.period G.lengths.2.2.1 G.lengths.2.2.2 P tests.field tests.speed e
    U vel s₀ l τ K C kp (φ:=φ lA) (χ:=χ lA) (continuous_iff_continuousAt.mpr fun s => (phase_deriv G.lam ε sign s₀ l₀ lA s).continuousAt) (labelCut_smooth ..)
    (fun _ hw _ tt => (knownMap hw tt).2) (fun _ hw _ tt => ss hw tt) _ (kest lA (ic hl) τ ht)
  intro w hw t tt
  let x := boxPoint G.D l w t
  have ax : x=E (t,w,l) := (knownMap hw tt).1
  have disk := G.label_disk hl hw
  have inset := closedBall_subset_ball (show G.b<2*G.b by linarith [G.pos]) disk
  have fset := closedBall_subset_ball (room.trans (half_lt_self f.bp)) disk
  by_cases hi : edgeWeight G.lam ε h<P x
  · have hh : edgeWeight G.lam ε h<Real.exp (-G.lam*(sign*w+ε*l^2)) := by
      rwa [show P x=Real.exp (-G.lam*(sign*w+ε*l^2)) from (G.labels ch qs hl hw tt).2.2.2.2] at hi
    obtain ⟨field,sp⟩ := tests.high_germs small dom eq qs covered (q:=(t,w,l)) inset fset unit G.lp ep (orient w hw) hh
    have raw : tests.speed x=vel (s₀+w,t) := ax ▸ sp.self_of_nhds
    apply collect_high cp (g:=tests.field) (χ:=χ lA) (s:=s₀+w) (t:=t)
      ((tagBump h hp).nonneg) (fun _ => (tagBump h hp).le_one) (ss hw tt) raw
    rw [show boxPoint G.D l w t=x from rfl,ax]
    have d : ((s₀+w)-s₀,l)∈closedBall (0:ℝ×ℝ) G.b := by simpa only [add_sub_cancel_left] using disk
    have eqn := js (s₀:=s₀) (s:=s₀+w) tt d tests.field U (fun i => by
      let path := fun s : ℝ => (t,s-s₀,l)
      have path0 : path (s₀+w)=(t,w,l) := by simp [path]
      have pathc : Continuous path := by dsimp [path];fun_prop
      have sm : ContinuousAt E (path (s₀+w)) := path0 ▸ (ch.periodic_fields dom eq qs (q:=(t,w,l)) (closedBall_subset_ball br disk)).2.1.continuousAt
      have germ := (field i).comp_tendsto (show Tendsto (E ∘ path) (𝓝 (s₀+w)) (𝓝 (E (t,w,l))) by
        rw [←path0]; exact sm.tendsto.comp pathc.continuousAt.tendsto)
      filter_upwards [germ, isOpen_Ioo.mem_nhds (inn (b:=s₀) hw)] with s hz hs
      have uf := (f.cartesian_samples dom eq qs (inn (b:=l₀) hl) (q:=(s,t)) hs i).1
      simp only [pressureSlice,lA,l₀,add_sub_cancel_left] at uf
      exact uf.trans hz.symm)
    simpa only [add_sub_cancel_left] using eqn
  · have mass := e_le tests.field tests.speed e x
    have cap' := capS lA (ic hl) (s₀+w) (ic hw) t tt
    exact cap'.trans ((low x (G.mem_compact_image hl hw tt) (le_of_not_gt hi)).trans
      (mass.trans (le_mul_of_one_le_left (mass_nonneg _ _ _ _) cp)))

/-- The second row alone admits a smooth compact error below every larger threshold. -/
theorem second_slice_with_low_error {sign ε cap : ℝ} (G : CommonBox Ω B p ψ y r H F sign ε cap)
    (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (unit : |sign|=1) (ep : 0<ε) (room : G.b<f.b/2)
    (orient : ∀ w∈Icc (-G.b) G.b, |ψ y+w-α|-|ψ y-α|=sign*w)
    {h : ℝ} {hp : 0<h} (size : 2*h≤G.b) (tests : PhysicalTests f G.O G.D (2*G.b) α h hp) :
    let P := tagPhase G.lam ε G.R G.L
    ∀ {b₁ : ℝ}, edgeWeight G.lam ε h<b₁ →
      ∃ e : Smooth, e.CS ∧ (∀ x,b₁≤P x → e x=0) ∧ ∃ K≥0, ∀ τ>0, ∀ l∈Icc G.D.l₀ G.D.l₁,
      G.D.slice (cn (τ^2)*density τ P (square tests.speed)) l ≤
        K*G.D.slice (lowerDensity τ P tests.field tests.speed+
          layerDensity τ P tests.field hessSq+density τ P (square e)) l := by
  intro P b₁ gap
  obtain ⟨M,mp,K,kp,row⟩ := G.actual_second_slice f dom eq qs covered unit ep room orient size tests
  obtain ⟨e,cs,van,amp⟩ := low_plateau P G.compact_image gap mp
  exact ⟨e,cs,van,K,kp,row e amp⟩

#print axioms actual_second_slice
#print axioms second_slice_with_low_error
end QSR.FrontResidual.CommonBox
