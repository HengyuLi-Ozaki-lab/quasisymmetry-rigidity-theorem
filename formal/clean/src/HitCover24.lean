import HitFlow24

/-! A hit within a bounded time on an open neighborhood of w implies a
uniform bounded time on a whole band. Central transitivity is needed only
on one level. On nearby levels the original two flows commute. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation QSR.CommutingFlows QSR.MagneticOrbit
open Set Filter
open scoped Topology ContDiff
open private two_times from QSR.Release2.front_residuals.surface_transport
set_option maxHeartbeats 1500000

variable {Ω L : Set V} {B u : Target.Field} {p ψ : Scalar} {w x : V}
  {R r H : ℝ} {F G : ℝ → V → V} {f : ℝ → ℝ}

theorem BandFlow.back (h : BandFlow L B F) (s : ℝ) (x : V) : F (-s) (F s x) = x := by
  rw [h.add,neg_add_cancel,h.zero]

theorem BandFlow.forward (h : BandFlow L B F) (s : ℝ) (x : V) : F s (F (-s) x) = x := by
  rw [h.add,add_neg_cancel,h.zero]

theorem BandFlow.fixedTime (h : BandFlow L B F) (t : ℝ) : Continuous (F t) :=
  h.smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem HitPair.transitive (pair : HitPair Ω B u p ψ w R F G) (pos : 0 < R)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (iw : w ∈ Ω) (rw : grad ψ w ≠ 0) (ix : x ∈ level Ω ψ w) :
    ∃ s t : ℝ, F s (G t w) = x := by
  let S := level Ω ψ w
  have sub : S ⊆ band Ω ψ w R := fun z iz => ⟨iz.1,by simp [iz.2,pos.le]⟩
  have a (s : ℝ) (z : S) : F s z ∈ S :=
    ⟨(pair.magnetic.stays z (sub z.2) s).1,(pair.first z (sub z.2) s).trans z.2.2⟩
  have b (t : ℝ) (z : S) : G t z ∈ S :=
    ⟨(pair.generator.stays z (sub z.2) t).1,(pair.second z (sub z.2) t).trans z.2.2⟩
  let flow : CompleteMagneticGeneratorFlows S B u :=
    ⟨fun s z => ⟨F s z,a s z⟩,fun t z => ⟨G t z,b t z⟩,
      fun z => Subtype.ext (pair.magnetic.zero z),fun z => Subtype.ext (pair.generator.zero z),
      fun s t z => Subtype.ext (pair.magnetic.add z s t).symm,
      fun s t z => Subtype.ext (pair.generator.add z s t).symm,
      fun s t z => Subtype.ext (pair.commute z (sub z.2) s t),
      fun z => pair.magnetic.velocity z (sub z.2),fun z => pair.generator.velocity z (sub z.2)⟩
  obtain ⟨compact,inside,reg⟩ := tokamak_regular_level_geometry ho hq.flux iw rw
  have conn := (strongQS_regular_flux_surface_pathConnected ho he hq iw rw).isConnected.isPreconnected
  obtain ⟨s,t,e⟩ := two_times he hq inside reg (fun _ h _ j => h.2.trans j.2.symm) compact conn
    flow ⟨w,subset_closure iw,rfl⟩ ⟨x,ix⟩
  exact ⟨s,t,congrArg Subtype.val e⟩

def Hits (F : ℝ → V → V) (T ψ : Scalar) (f : ℝ → ℝ) (H : ℝ) (x : V) : Prop :=
  ContDiffAt ℝ ∞ f (ψ x) ∧ ∃ s ∈ Icc (-H) H, T (F s x) = f (ψ (F s x))

theorem hits_mono {T : Scalar} {J : ℝ} (le : H ≤ J) (h : Hits F T ψ f H x) :
    Hits F T ψ f J x := by
  obtain ⟨m,s,hs,e⟩ := h
  exact ⟨m,s,⟨(neg_le_neg le).trans hs.1,hs.2.trans le⟩,e⟩

theorem HitPair.move (pair : HitPair Ω B u p ψ w R F G)
    (ix : x ∈ band Ω ψ w R) (hit : Hits F (totalPressure p B) ψ f H x) (s t : ℝ) :
    Hits F (totalPressure p B) ψ f (H + |s|) (F s (G t x)) := by
  obtain ⟨sm,d,hd,eq⟩ := hit
  refine ⟨?_,d-s,?_,?_⟩
  · rw [pair.first _ (pair.generator.stays x ix t),pair.second x ix]
    exact sm
  · exact ⟨by linarith only [le_abs_self s,hd.1],by linarith only [neg_le_abs s,hd.2]⟩
  · rw [pair.magnetic.add,sub_add_cancel,pair.commute x ix,
      pair.total _ (pair.magnetic.stays x ix d),pair.second _ (pair.magnetic.stays x ix d)]
    exact eq

theorem HitPair.cover (pair : HitPair Ω B u p ψ w R F G) (pos : 0 < R)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (iw : w ∈ Ω) (rw : grad ψ w ≠ 0)
    (near : ∀ᶠ z in 𝓝 w, z ∈ band Ω ψ w R ∧ Hits F (totalPressure p B) ψ f H z) :
    ∃ J : ℝ, 0 < J ∧ level Ω ψ w ⊆ interior {z | Hits F (totalPressure p B) ψ f J z} := by
  let U := fun c : ℝ => interior {z | Hits F (totalPressure p B) ψ f c z}
  have m : Monotone U := by
    intro c d cd
    exact interior_mono (fun _ h => hits_mono cd h)
  have cover : level Ω ψ w ⊆ ⋃ c : ℝ, U c := by
    intro x ix
    obtain ⟨s,t,rfl⟩ := pair.transitive pos ho he hq iw rw ix
    refine mem_iUnion.mpr ⟨H+|s|,mem_interior_iff_mem_nhds.mpr ?_⟩
    have tp : Tendsto (fun y => G (-t) (F (-s) y)) (𝓝 (F s (G t w))) (𝓝 w) := by
      have e := ((pair.generator.fixedTime (-t)).comp
        (pair.magnetic.fixedTime (-s))).continuousAt (x:=F s (G t w))
      simpa only [ContinuousAt,Function.comp_apply,pair.magnetic.back,pair.generator.back]
        using e
    filter_upwards [tp.eventually near] with y hy
    have z := pair.move hy.1 hy.2 s t
    rw [pair.generator.forward,pair.magnetic.forward] at z
    exact z
  have ck : IsCompact (level Ω ψ w) := (tokamak_regular_level_geometry ho hq.flux iw rw).1
  obtain ⟨c,h⟩ := ck.elim_directed_cover U (fun _ => isOpen_interior) cover m.directed_le
  exact ⟨max c 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),h.trans (m (le_max_left ..))⟩

theorem HitPair.narrow (pair : HitPair Ω B u p ψ w R F G) (le : r ≤ R) :
    BandFlow (band Ω ψ w r) B F := by
  refine ⟨pair.magnetic.smooth,pair.magnetic.zero,pair.magnetic.add,?_,
    fun x ix => pair.magnetic.velocity x (band_mono le ix)⟩
  intro x ix t
  exact ⟨(pair.magnetic.stays x (band_mono le ix) t).1,by rw [pair.first x (band_mono le ix)]; exact ix.2⟩

end QSR.DC.Rate
