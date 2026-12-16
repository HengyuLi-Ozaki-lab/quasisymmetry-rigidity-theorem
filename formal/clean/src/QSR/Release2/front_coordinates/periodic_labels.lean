import QSR.Release2.front_coordinates.periodic_chart
import QSR.Release2.front_coupling.projected_family_background
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Global smooth extensions preserving a fixed compact label rectangle as a germ.
The same two scalar maps work for every amplitude and coefficient; the angle is untouched. -/
noncomputable section
namespace QSR.FrontPeriodic
open Set Function Filter QSR.ProjectedTransport
open scoped Topology ContDiff Manifold

structure Clamp (K I : Set ℝ) where
  val : ℝ→ℝ
  smooth : ContDiff ℝ ∞ val
  inside : ∀ x, val x∈I
  germ : ∀ x∈K, val =ᶠ[𝓝 x] id

/-- One cutoff with values in [0,1] retracts every exterior label into the interval,
while preserving a neighborhood of the compact labels. -/
theorem exists_clamp {K I : Set ℝ} (k : IsCompact K) (oI : IsOpen I) (cI : Convex ℝ I)
    (inside : K⊆I) (nonempty : I.Nonempty) : Nonempty (Clamp K I) := by
  obtain ⟨x₀,m₀⟩ := nonempty
  obtain ⟨χ,h0,h1,b⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ,ℝ)
    oI.isClosed_compl k.isClosed (disjoint_left.mpr fun _ a h => a (inside h))
  let f := fun x : ℝ => χ x*x+(1-χ x)*x₀
  have sc : ContDiff ℝ ∞ (fun x => χ x) := χ.contMDiff.contDiff
  refine ⟨f,(sc.mul contDiff_id).add ((contDiff_const.sub sc).mul contDiff_const),fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x∈I
    · exact cI hx m₀ (b x).1 (sub_nonneg.mpr (b x).2) (by ring)
    · have z := (eventually_nhdsSet_iff_forall.mp h0 x hx).self_of_nhds
      simpa [f,z] using m₀
  · filter_upwards [eventually_nhdsSet_iff_forall.mp h1 x hx] with y hy
    simp [f,hy]

abbrev Three := ℝ × (ℝ × ℝ)
def labels (q : Three) : ℝ × ℝ := (q.1,q.2.1)
def strip (I J : Set ℝ) := {p : Three | p.1∈I ∧ p.2.1∈J}

/-- All-label/local-angle representation in the label order (total pressure, flux, angle). -/
structure LocalLoop (T : ℝ) (I J : Set ℝ) where
  val : Three→ℝ
  smooth : ∀ p∈strip I J, ContDiffAt ℝ ∞ val p
  per : ∀ l∈I, ∀ r∈J, Periodic (fun t => val (l,r,t)) T

variable {K M I J : Set ℝ}
namespace Clamp
variable (b : Clamp K I) (c : Clamp M J)
def pair (q : ℝ×ℝ) : ℝ×ℝ := (b.val q.1,c.val q.2)
def args (q : Three) : Three := (b.val q.1,c.val q.2.1,q.2.2)

theorem pair_smooth : ContDiff ℝ ∞ (b.pair c) :=
  (b.smooth.comp contDiff_fst).prodMk (c.smooth.comp contDiff_snd)

theorem args_smooth : ContDiff ℝ ∞ (b.args c) :=
  (b.smooth.comp contDiff_fst).prodMk
    ((c.smooth.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))

theorem pair_germ {p : ℝ×ℝ} (h : p∈K ×ˢ M) : b.pair c =ᶠ[𝓝 p] id := by
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually (b.germ p.1 h.1),
    continuous_snd.continuousAt.tendsto.eventually (c.germ p.2 h.2)] with w h₁ h₂
  exact Prod.ext h₁ h₂

theorem args_germ {p : Three} (h : p∈strip K M) : b.args c =ᶠ[𝓝 p] id := by
  have fs : Continuous (fun x : Three => x.2.1) := continuous_fst.comp continuous_snd
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually (b.germ p.1 h.1),
    fs.continuousAt.tendsto.eventually (c.germ p.2.1 h.2)] with w h₁ h₂
  exact Prod.ext h₁ (Prod.ext h₂ rfl)

theorem scalar_smooth {f : ℝ×ℝ→ℝ} (s : ∀ q∈I ×ˢ J, ContDiffAt ℝ ∞ f q) :
    ContDiff ℝ ∞ (f ∘ b.pair c) := contDiff_iff_contDiffAt.mpr fun q =>
  (s _ ⟨b.inside _,c.inside _⟩).comp q (b.pair_smooth c).contDiffAt

def extendRow {T : ℝ} (f : LocalLoop T I J) (l : ℝ) : Loop T where
  val x := f.val (b.args c (l,x))
  smooth := by
    have full : ContDiff ℝ ∞ (f.val ∘ b.args c) := contDiff_iff_contDiffAt.mpr fun p =>
      (f.smooth _ ⟨b.inside _,c.inside _⟩).comp p (b.args_smooth c).contDiffAt
    exact full.comp (contDiff_const.prodMk contDiff_id)
  period r := f.per _ (b.inside _) _ (c.inside _)

theorem extendRow_joint {T : ℝ} (f : LocalLoop T I J) : Joint (fun l => ((b.extendRow c f) l).val) :=
  contDiff_iff_contDiffAt.mpr fun p => (f.smooth _ ⟨b.inside _,c.inside _⟩).comp p (b.args_smooth c).contDiffAt

theorem extendRow_agrees {T : ℝ} (f : LocalLoop T I J) {p : Three} (h : p∈strip K M) :
    uncurry (fun l => ((b.extendRow c f) l).val) =ᶠ[𝓝 p] f.val :=
  (b.args_germ c h).mono fun _ e => congrArg f.val e
end Clamp

#print axioms exists_clamp
#print axioms Clamp.extendRow_joint
#print axioms Clamp.extendRow_agrees
end QSR.FrontPeriodic
