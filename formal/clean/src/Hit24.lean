import HitPatch24
import HitCover24

/-! A single transverse total-pressure profile, a single flow and a
uniform bound for the first hit; neither flow time nor band width is
assumed to be a period. Only regularity of the marked level is required. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation QSR.TokamakMeridionalObstruction
open Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1350000

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {w v : V}
  {R : ℝ} {F G : ℝ → V → V}

theorem HitPair.local_hit (pair : HitPair Ω B u p ψ w R F G) (pos : 0 < R)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (iw : w ∈ Ω) (rw : grad ψ w ≠ 0) :
    ∃ f : ℝ → ℝ, ∀ᶠ z in 𝓝 w, z ∈ band Ω ψ w R ∧ Hits F (totalPressure p B) ψ f 1 z := by
  let v := fluxNormal ψ w
  have unit : fderiv ℝ ψ w v = 1 := QSR.GradedFront.first_normal_flux rw
  obtain ⟨f,hf⟩ := hit_profile ho he hq.flux iw rw pos unit
  have i : w ∈ band Ω ψ w R := ⟨subset_closure iw,by simp [pos.le]⟩
  refine ⟨f,?_⟩
  rw [← patch_open pair.magnetic pair.generator i hq iw unit,Filter.eventually_map]
  have vt (j : Fin 3) : Tendsto (fun z : V => z j) (𝓝 0) (𝓝 (0:ℝ)) :=
    (continuous_apply j).continuousAt
  have time : ∀ᶠ z : V in 𝓝 0, z 1 ∈ Icc (-1:ℝ) 1 :=
    vt 1 (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [(vt 0).eventually hf,time] with z hz ht
  obtain ⟨iz,sm,eq⟩ := hz
  have ig := pair.generator.stays _ iz (z 2)
  unfold hitPatch
  refine ⟨pair.magnetic.stays _ ig _,?_, -(z 1),
    ⟨neg_le_neg ht.2,by linarith only [ht.1]⟩,?_⟩
  · rw [pair.first _ ig,pair.second _ iz]
    exact sm
  · rw [pair.magnetic.back,pair.total _ iz,pair.second _ iz]
    exact eq

theorem hit_section (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (iw : w ∈ Ω) (rw : grad ψ w ≠ 0) :
    ∃ (F : ℝ → V → V) (f : ℝ → ℝ) (H R : ℝ), 0 < H ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r < R → BandFlow (band Ω ψ w r) B F ∧
        ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ f (ψ x) ∧
          ∃ s ∈ Set.Icc (-H) H, totalPressure p B (F s x) = f (ψ (F s x)) := by
  have sub : level Ω ψ w ⊆ Ω := (tokamak_regular_level_geometry ho hq.flux iw rw).2.1
  obtain ⟨D,hD,ins⟩ := narrow_bands ho hq.flux ho.isOpen sub
  have pos := half_pos hD
  obtain ⟨F,G,pair⟩ := hit_pair ho he hq (ins _ (half_lt_self hD))
  obtain ⟨f,near⟩ := pair.local_hit pos ho he hq iw rw
  obtain ⟨H,hH,cover⟩ := pair.cover pos ho he hq iw rw near
  obtain ⟨R,hR,good⟩ := narrow_bands ho hq.flux isOpen_interior cover
  refine ⟨F,f,H,min (D/2) R,hH,lt_min pos hR,?_⟩
  intro r _ hr
  exact ⟨pair.narrow (le_of_lt (lt_min_iff.mp hr).1),
    fun x ix => by have j := interior_subset (good _ (lt_min_iff.mp hr).2 ix); exact j⟩

end QSR.DC.Rate
