import QSR.Release2.a3_turn.turn_intrinsic
import QSR.Release2.a3.inner_band_jets
import QSR.Release2.front_coupling.original_phase

noncomputable section
namespace QSR.FrontCramer.NormalDivision
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.TokamakMeridionalObstruction QSR.GradedFront QSR.CommutingFlows
open QSR.RotationVariation QSR.FrontCramer.Turn QSR.MagneticWiener.FlowExistence Set Filter Matrix MeasureTheory
open scoped Topology ContDiff Manifold
open private normalJet_smooth from QSR.Release2.a3.inner_band_jets

/-- A single smooth map on the physical ambient space joins each point of an
open collar to its reference level along an actual normalized normal trajectory. -/
structure Collar (Ω : Set V) (ψ : Scalar) (y : V) where
  O : Set V
  openO : IsOpen O
  cover : level Ω ψ y⊆O
  map : V×ℝ→V
  smooth : ContDiff ℝ ∞ map
  regular : ∀ x∈O,∀ t∈uIcc (0:ℝ) 1,map (x,t)∈Ω ∧ grad ψ (map (x,t))≠0
  velocity : ∀ x∈O,∀ t∈uIcc (0:ℝ) 1,
    HasDerivAt (fun s => map (x,s)) ((ψ x-ψ y) • fluxNormal ψ (map (x,t))) t
  start : ∀ x∈O,map (x,0)∈level Ω ψ y
  finish : ∀ x∈O,map (x,1)=x
  fixed : ∀ x∈level Ω ψ y,∀ t,map (x,t)=x

private theorem compact_normal {Ω R S : Set V} {ψ : Scalar} (dom : Domain Ω) (op : IsOpen R)
    (sub : R⊆Ω) (cs : IsCompact S) (sr : S⊆R) (sm : ∀ x∈R,ContDiffAt ℝ ∞ (fluxNormal ψ) x) :
    ∃ (Y : Field) (U : Set V),ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧
      IsOpen U ∧ S⊆U ∧ U⊆R ∧ EqOn Y (fluxNormal ψ) U := by
  have dis : Disjoint Rᶜ S := disjoint_left.mpr fun x hx hs => hx (sr hs)
  obtain ⟨χ,h0,h1,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ,V) op.isClosed_compl cs.isClosed dis
  let Y := fun x : V => χ x • fluxNormal ψ x
  have off {x : V} (hx : x∉R) : Y=ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp h0 x hx] with z hz using by simp [Y,hz]
  have sy : ContDiff ℝ ∞ Y := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x∈R
    · exact χ.contMDiff.contDiff.contDiffAt.smul (sm x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (off hx)
  refine ⟨Y,R ∩ interior {x | χ x=1},sy,
    HasCompactSupport.intro dom.bounded.isCompact_closure (fun x hx => (off (fun hr => hx (subset_closure (sub hr)))).self_of_nhds),
    op.inter isOpen_interior,fun x hx => ⟨sr hx,mem_interior_iff_mem_nhds.mpr (eventually_nhdsSet_iff_forall.mp h1 x hx)⟩,
    inter_subset_left,?_⟩
  intro x hx
  change χ x • fluxNormal ψ x=_
  rw [show χ x=1 from interior_subset (s:={z | χ z=1}) hx.2,one_smul]

/-- Actual flux-normal flow collar obtained from the original fields. No
normal coordinate, extension, flow, projection or common tube is assumed. -/
theorem original_collar {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) : Nonempty (Collar Ω ψ y) := by
  let S := level Ω ψ y
  let R := {x : V | x∈Ω ∧ grad ψ x≠0}
  obtain ⟨compact,inside,reg⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  have op : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have df := smoothAt_of_near qs.flux.smoothFlux (subset_closure hx.1)
    have cg : ContinuousAt (grad ψ) x := (coordGradient.contDiff.contDiffAt.comp x (df.fderiv_right (m:=∞) (by simp))).continuousAt
    exact inter_mem (dom.isOpen.mem_nhds hx.1) (cg.eventually_ne hx.2)
  obtain ⟨Y,U,sy,cy,ou,su,ur,agree⟩ := compact_normal dom op (fun _ hx => hx.1) compact
    (fun x hx => ⟨inside hx,reg x hx⟩) (fun _ hx => (frame_smooth he qs hx.1 hx.2).2)
  obtain ⟨P,W,ow,sw,_,pw⟩ := QSR.FrontCarleman.extend_scalar_near_compact (f:=ψ) dom
    (fun x hx => smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)) compact inside
  obtain ⟨F⟩ := global_flow_compact sy cy
  have cf := global_flow_continuous F sy cy
  have smooth := smooth_global_of_zero F (smooth_at_zero_of_substitution sy
    (QSR.Nemytskii.contDiff_compact_substitution (K:=UnitTime) sy) F cf)
  let G (q : V×ℝ) := F.atTime ((q.2-1)*(P q.1-ψ y)) q.1
  have gS : ContDiff ℝ ∞ G := smooth.comp (((contDiff_snd.sub contDiff_const).mul
    ((P.regular.comp contDiff_fst).sub contDiff_const)).prodMk contDiff_fst)
  have fixed (x : V) (hx : x∈S) (t : ℝ) : G (x,t)=x := by
    change F.atTime ((t-1)*(P x-ψ y)) x=x
    rw [pw (sw hx),hx.2,sub_self,mul_zero,F.zero]
  have rectangle : S ×ˢ uIcc (0:ℝ) 1⊆G ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    change G (x,t)∈U
    rw [fixed x hx t]
    exact su hx
  obtain ⟨D,J,od,_,sd,js,tube⟩ := generalized_tube_lemma compact isCompact_uIcc (ou.preimage gS.continuous) rectangle
  let O := D∩W
  have inU {x : V} (hx : x∈O) {t : ℝ} (ht : t∈uIcc (0:ℝ) 1) : G (x,t)∈U := tube ⟨hx.1,js ht⟩
  have finish (x : V) (_ : x∈O) : G (x,1)=x := by simp [G,F.zero]
  have speed (x : V) (hx : x∈O) (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => G (x,s)) ((ψ x-ψ y) • fluxNormal ψ (G (x,t))) t := by
    let v := P x-ψ y
    have lin : HasDerivAt (fun s : ℝ => (s-1)*v) v t := by simpa using (((hasDerivAt_id t).sub_const 1).mul_const v)
    have der := (F.velocity x ((t-1)*v)).scomp t lin
    change HasDerivAt (fun s => G (x,s)) (v • Y (G (x,t))) t at der
    simpa only [v,pw hx.2,agree (inU hx ht)] using der
  refine ⟨⟨O,od.inter ow,fun x hx => ⟨sd hx,sw hx⟩,G,gS,
    fun _ hx _ ht => ur (inU hx ht),speed,?_,finish,fixed⟩⟩
  intro x hx
  have der (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt (fun s => ψ (G (x,s))) (ψ x-ψ y) t := by
    have rg := ur (inU hx ht)
    have sf := (smoothAt_of_near qs.flux.smoothFlux (subset_closure rg.1)).differentiableAt (by simp)
    have d := sf.hasFDerivAt.comp_hasDerivAt t (speed x hx t ht)
    have n : fderiv ℝ ψ (G (x,t)) (fluxNormal ψ (G (x,t)))=1 := first_normal_flux rg.2
    simpa only [map_smul,smul_eq_mul,n,mul_one] using d
  have delta := intervalIntegral.integral_eq_sub_of_hasDerivAt der (intervalIntegrable_const)
  rw [intervalIntegral.integral_const,finish x hx] at delta
  exact ⟨subset_closure ((ur (inU hx left_mem_uIcc)).1),by
    simp only [sub_zero,one_smul] at delta
    linarith⟩

#print axioms original_collar
end QSR.FrontCramer.NormalDivision
