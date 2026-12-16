import QSR.Release2.a3_divergence.physical_cramer
import QSR.Release2.mb.regular_surface
import QSR.Release2.circle_front_linear.smooth_flow_existence

noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.RotationVariation QSR.FluxTransport QSR.VacuumRank QSR.CommutingFlows
open QSR.MagneticWiener.FlowExistence Set Filter Matrix
open scoped Topology ContDiff
open private extend_near_compact from QSR.Release2.mb.complete_surface
open private generator_total from QSR.TransverseFlux
open private positive_strength total_smooth sqrtInverse from QSR.Release2.a3_divergence.physical_cramer

/-- A bilateral ambient coframe with its exact two coefficient values at the point. -/
def CoefficientGerm (B : Field) (p ψ : Scalar) (L M : ℝ) (y : V) : Prop :=
  ∃ l m : Scalar,l y=L ∧ m y=M ∧
    ∀ᶠ z in 𝓝 y,ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ m z ∧ CramerAt B p ψ l m z

theorem labelQ_eq {Ω : Set V} {B : Field} {p : Scalar} (he : Equilibrium Ω B p)
    {x : V} (hx : x∈Ω) : labelQ B p x=(Real.sqrt (strength B x))⁻¹*alongB B x := by
  have sb := (data_smooth (smoothAt_of_near he.smoothB (subset_closure hx))).1.differentiableAt (by simp)
  have sp := (smoothAt_of_near he.smoothP (subset_closure hx)).differentiableAt (by simp)
  have dp : fderiv ℝ p x (B x)=0 := by rw [←eval_grad,←he.force x hx]; exact dot_cross_self _ _
  change fderiv ℝ (fun z => 2*p z+strength B z) x ((Real.sqrt (strength B x))⁻¹ • B x)=_
  rw [map_smul,fderiv_add (sp.const_mul 2) sb,fderiv_const_mul sp]
  change _*(2*fderiv ℝ p x (B x)+alongB B x)=_
  rw [dp,mul_zero,zero_add]

theorem generator_preserves_labelQ {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) :
    DifferentiableAt ℝ (labelQ B p) x ∧ fderiv ℝ (labelQ B p) x (u x)=0 := by
  have germ : labelQ B p =ᶠ[𝓝 x] fun z => (Real.sqrt (strength B z))⁻¹*alongB B z :=
    Filter.mem_of_superset (dom.isOpen.mem_nhds hx) (fun _ hz => labelQ_eq he hz)
  have ds := sqrtInverse he hx
  have db := (data_smooth (smoothAt_of_near he.smoothB (subset_closure hx))).2.1.differentiableAt (by simp)
  have df := (ds.mul db.hasFDerivAt).congr_of_eventuallyEq germ
  have inv := generator_invariants dom he qs hx
  refine ⟨df.differentiableAt,?_⟩
  rw [df.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,inv.1,inv.2.1,mul_zero,add_zero]

/-- Pull a differential identity back using actual equality of the three
scalar germs under a smooth return map. No inverse derivative premise is needed. -/
private theorem return_cramer {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {G : Field} (sm : ContDiff ℝ ∞ G) {x : V} (ig : G x∈Ω)
    (pψ : ψ ∘ G =ᶠ[𝓝 x] ψ) (pT : totalPressure p B ∘ G =ᶠ[𝓝 x] totalPressure p B)
    (pQ : labelQ B p ∘ G =ᶠ[𝓝 x] labelQ B p) {L M : ℝ}
    (mark : CoefficientGerm B p ψ L M (G x)) : CoefficientGerm B p ψ L M x := by
  obtain ⟨l,m,le,me,h⟩ := mark
  have near := sm.continuous.continuousAt.tendsto.eventually (h.and (dom.isOpen.mem_nhds ig))
  refine ⟨l ∘ G,m ∘ G,le,me,?_⟩
  filter_upwards [near,pψ.eventuallyEq_nhds,pT.eventuallyEq_nhds,pQ.eventuallyEq_nhds] with z hz ψe Te Qe
  obtain ⟨⟨sl,sm',cr⟩,inside⟩ := hz
  refine ⟨sl.comp z sm.contDiffAt,sm'.comp z sm.contDiffAt,?_⟩
  have gD := sm.differentiable (by simp) z
  have pull (f : Scalar) (d : DifferentiableAt ℝ f (G z)) (e : f ∘ G =ᶠ[𝓝 z] f) :
      (fderiv ℝ f (G z)).comp (fderiv ℝ G z)=fderiv ℝ f z := by
    rw [← fderiv_comp z d gD,e.fderiv_eq]
  ext v
  have eq := DFunLike.congr_fun cr (fderiv ℝ G z v)
  change fderiv ℝ ψ (G z) (fderiv ℝ G z v)=l (G z)*fderiv ℝ (totalPressure p B) (G z) (fderiv ℝ G z v)+
    m (G z)*fderiv ℝ (labelQ B p) (G z) (fderiv ℝ G z v) at eq
  change fderiv ℝ ψ z v=l (G z)*fderiv ℝ (totalPressure p B) z v+m (G z)*fderiv ℝ (labelQ B p) z v
  rw [←pull ψ ((smoothAt_of_near qs.flux.smoothFlux (subset_closure inside)).differentiableAt (by simp)) ψe,
    ←pull _ ((total_smooth he inside).differentiableAt (by simp)) Te,
    ←pull _ (generator_preserves_labelQ dom he qs inside).1 Qe]
  exact eq

private theorem invariant_return {Y u : Field} (F : GlobalFlow Y) (cf : Continuous (fun q : ℝ×V => F.atTime q.1 q.2))
    {O : Set V} (op : IsOpen O) {a : V} {t : ℝ} (route : ∀ s∈uIcc 0 t,F.atTime s a∈O)
    (agree : EqOn Y u O) {f : Scalar} (df : ∀ q∈O,DifferentiableAt ℝ f q ∧ fderiv ℝ f q (u q)=0) :
    f ∘ F.atTime t =ᶠ[𝓝 a] f := by
  have incl : (uIcc 0 t) ×ˢ ({a} : Set V)⊆(fun q : ℝ×V => F.atTime q.1 q.2) ⁻¹' O := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have : x=a := hx
    exact this ▸ route s hs
  obtain ⟨J,D,_,od,jd,ad,tube⟩ := generalized_tube_lemma isCompact_uIcc isCompact_singleton (op.preimage cf) incl
  filter_upwards [od.mem_nhds (ad (mem_singleton a))] with z hz
  have der (s : ℝ) (hs : s∈uIcc 0 t) : HasDerivAt (fun v => f (F.atTime v z)) 0 s := by
    have ins : F.atTime s z∈O := tube (show (s,z)∈J×ˢD from ⟨jd hs,hz⟩)
    obtain ⟨dif,van⟩ := df _ ins
    simpa only [agree ins,van] using dif.hasFDerivAt.comp_hasDerivAt s (F.velocity z s)
  have eq := (convex_Icc (min 0 t) (max 0 t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun s => f (F.atTime s z)) (f':=fun _ => 0) (fun s hs => (der s hs).hasDerivWithinAt)
    (C:=0) (fun _ _ => by simp) (left_mem_uIcc) (right_mem_uIcc)
  simpa [←dist_eq_norm,F.zero] using eq

/-- On any original complete generator arc in a compact interior set, all real
times carry the same two coframe coefficient values, as ambient smooth germs. -/
theorem transport_along_generator {Ω S : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (compact : IsCompact S) (inside : S⊆Ω) {γ : ℝ→V} (memS : ∀ t,γ t∈S)
    (ode : ∀ t,HasDerivAt γ (u (γ t)) t) {L M : ℝ} (mark : CoefficientGerm B p ψ L M (γ 0)) (t : ℝ) :
    CoefficientGerm B p ψ L M (γ t) := by
  obtain ⟨Y,sy,cy,near⟩ := extend_near_compact dom qs.smoothU compact inside
  obtain ⟨F⟩ := global_flow_compact sy cy
  have cf := global_flow_continuous F sy cy
  have global := smooth_global_of_zero F (smooth_at_zero_of_substitution sy
    (QSR.Nemytskii.contDiff_compact_substitution (K:=UnitTime) sy) F cf)
  obtain ⟨K,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cy sy (by simp)
  have sh (s : ℝ) : HasDerivAt (fun r => γ (r+t)) (Y (γ (s+t))) s := by
    simpa only [(near _ (memS (s+t))).self_of_nhds] using HasDerivAt.comp_add_const s t (ode (s+t))
  have atZero : F.atTime 0 (γ t)=γ (0+t) := by simp [F.zero]
  have eq := ODE_solution_unique_univ (v:=fun _ => Y) (s:=fun _ => univ) (fun _ => lip.lipschitzOnWith)
    (fun s => ⟨F.velocity (γ t) s,mem_univ _⟩) (fun s => ⟨sh s,mem_univ _⟩) atZero
  let O := interior {q : V | q∈Ω ∧ Y q=u q}
  have members {q : V} (hq : q∈S) : q∈O :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (dom.isOpen.mem_nhds (inside hq)) (near q hq))
  have route (s : ℝ) (_ : s∈uIcc 0 (-t)) : F.atTime s (γ t)∈O := congrFun eq s ▸ members (memS (s+t))
  let G := F.atTime (-t)
  have back : G (γ t)=γ 0 := by simpa only [G,neg_add_cancel] using congrFun eq (-t)
  have smooth : ContDiff ℝ ∞ G := global.comp (contDiff_const.prodMk contDiff_id)
  have pull (f : Scalar) (first : ∀ q∈Ω,DifferentiableAt ℝ f q ∧ fderiv ℝ f q (u q)=0) :
      f ∘ G =ᶠ[𝓝 (γ t)] f :=
    invariant_return F cf isOpen_interior route (fun _ hx => (interior_subset hx).2) (fun q hq => first q (interior_subset hq).1)
  apply return_cramer dom he qs smooth (back ▸ inside (memS 0)) _ _ _ (back ▸ mark)
  · exact pull ψ fun q hq => ⟨(smoothAt_of_near qs.flux.smoothFlux (subset_closure hq)).differentiableAt (by simp),
      (interior_identities dom he qs hq).1⟩
  · exact pull _ fun q hq => ⟨(total_smooth he hq).differentiableAt (by simp),generator_total dom he qs hq⟩
  · exact pull _ fun _ hq => generator_preserves_labelQ dom he qs hq

#print axioms labelQ_eq
#print axioms generator_preserves_labelQ
#print axioms transport_along_generator
end QSR.FrontCramer
