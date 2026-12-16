import FlowData24

/-! Smooth whole-space extensions simultaneous over a closed flux band.
Every level in the band is preserved for all positive and negative times. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation QSR.CommutingFlows
open QSR.MagneticWiener.FlowExistence Set Filter
open scoped Topology ContDiff
open private preserves_level extend_near_compact from QSR.Release2.mb.complete_surface
open private generator_total from QSR.TransverseFlux
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer
set_option maxHeartbeats 1400000

variable {Ω L : Set V} {B u X Y : Target.Field} {p ψ : Scalar} {w x : V}
  {R r : ℝ} {F G : ℝ → V → V}

theorem hit_smooth (F : GlobalFlow X) (sx : ContDiff ℝ ∞ X) (cx : HasCompactSupport X) :
    ContDiff ℝ ∞ (fun z : ℝ × V => F.atTime z.1 z.2) :=
  smooth_global_of_zero F (smooth_at_zero_of_substitution sx
    (QSR.Nemytskii.contDiff_compact_substitution (K:=UnitTime) sx) F
    (global_flow_continuous F sx cx))

theorem hit_invariant (ho : Domain Ω) (hf : Flux Ω B p ψ)
    (ins : band Ω ψ w R ⊆ Ω) (F : GlobalFlow Y)
    (germ : ∀ x ∈ band Ω ψ w R, Y =ᶠ[𝓝 x] X) (tang : ∀ x∈Ω, fderiv ℝ ψ x (X x) = 0)
    (ix : x ∈ band Ω ψ w R) (t : ℝ) :
    F.atTime t x ∈ band Ω ψ w R ∧ ψ (F.atTime t x) = ψ x := by
  have mem : x ∈ band Ω ψ x 0 := ⟨ix.1,by simp⟩
  have eq (y : V) (hy : y ∈ band Ω ψ x 0) : ψ y = ψ x :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hy.2)
  have sub : band Ω ψ x 0 ⊆ band Ω ψ w R :=
    fun y hy => ⟨hy.1,by rw [eq y hy]; exact ix.2⟩
  have inv := preserves_level ho hf F _ (band_closed hf x 0) (sub.trans ins) eq
    (fun _ hy e => ⟨subset_closure hy,by simp [e]⟩) (fun y hy => germ y (sub hy)) tang
  exact ⟨sub (inv t mem),eq _ (inv t mem)⟩

theorem hit_build (ho : Domain Ω) (hf : Flux Ω B p ψ)
    (ins : band Ω ψ w R ⊆ Ω) (F : GlobalFlow Y) (sy : ContDiff ℝ ∞ Y)
    (cy : HasCompactSupport Y) (germ : ∀ x ∈ band Ω ψ w R, Y =ᶠ[𝓝 x] X)
    (tang : ∀ x∈Ω, fderiv ℝ ψ x (X x) = 0) :
    BandFlow (band Ω ψ w R) X F.atTime ∧
      ∀ x ∈ band Ω ψ w R, ∀ t, ψ (F.atTime t x) = ψ x := by
  have inv := fun {x} (ix : x ∈ band Ω ψ w R) => hit_invariant ho hf ins F germ tang ix
  refine ⟨⟨hit_smooth F sy cy,F.zero,F.add,fun _ ix t => (inv ix t).1,?_⟩,
    fun _ ix t => (inv ix t).2⟩
  intro x ix t
  rw [← (germ _ (inv ix t).1).self_of_nhds]
  exact F.velocity x t

theorem BandFlow.total (h : BandFlow L u G)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ins : L ⊆ Ω) (ix : x ∈ L) (t : ℝ) :
    totalPressure p B (G t x) = totalPressure p B x := by
  have dz (s : ℝ) : HasDerivAt (fun a => totalPressure p B (G a x)) 0 s := by
    have i := ins (h.stays x ix s)
    have e := ((total_smooth he i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (h.velocity x ix s)
    rw [show fderiv ℝ (totalPressure p B) (G s x) (u (G s x)) = 0 from
      generator_total ho he hq i] at e
    exact e
  simpa only [h.zero] using is_const_of_deriv_eq_zero
    (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0

structure HitPair (Ω : Set V) (B u : Target.Field) (p ψ : Scalar)
    (w : V) (R : ℝ) (F G : ℝ → V → V) : Prop where
  magnetic : BandFlow (band Ω ψ w R) B F
  generator : BandFlow (band Ω ψ w R) u G
  first : ∀ x ∈ band Ω ψ w R, ∀ t, ψ (F t x) = ψ x
  second : ∀ x ∈ band Ω ψ w R, ∀ t, ψ (G t x) = ψ x
  total : ∀ x ∈ band Ω ψ w R, ∀ t, totalPressure p B (G t x) = totalPressure p B x
  commute : ∀ x ∈ band Ω ψ w R, ∀ s t, F s (G t x) = G t (F s x)

theorem hit_pair (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ins : band Ω ψ w R ⊆ Ω) : ∃ F G, HitPair Ω B u p ψ w R F G := by
  have comp := band_compact ho hq.flux w R
  obtain ⟨X,sx,cx,hx⟩ := extend_near_compact ho he.smoothB comp ins
  obtain ⟨Y,sy,cy,hy⟩ := extend_near_compact ho hq.smoothU comp ins
  obtain ⟨F⟩ := global_flow_compact sx cx
  obtain ⟨G⟩ := global_flow_compact sy cy
  obtain ⟨f,ef⟩ := hit_build ho hq.flux ins F sx cx hx
    (fun x ix => (eval_grad _ _ _).symm.trans (hq.flux.fieldTangent x ix))
  obtain ⟨g,eg⟩ := hit_build ho hq.flux ins G sy cy hy
    (fun _ ix => (interior_identities ho he hq ix).1)
  refine ⟨_,_,f,g,ef,eg,fun _ ix => g.total ho he hq ins ix,?_⟩
  apply flow_rectangle F G sx sy cx cy (fun t _ ix => f.stays _ ix t) (fun t _ ix => g.stays _ ix t)
  intro x ix
  rw [(hx x ix).fderiv_eq,(hy x ix).fderiv_eq,(hx x ix).self_of_nhds,(hy x ix).self_of_nhds]
  exact (sub_eq_zero.mp (interior_identities ho he hq (ins ix)).2.1).symm

end QSR.DC.Rate
