import QSR.Release2.mb.commuting_global
import QSR.TokamakFluxFront

/-! Cut the original magnetic fields off outside a compact regular flux surface,
and preserve that entire surface under the associated complete flows. -/
noncomputable section
namespace QSR.CommutingFlows
open QSR.LocalJet QSR.Target Set Metric Filter Function Matrix
open scoped ContDiff Topology Manifold

private theorem extend_near_compact {Ω S : Set V} {X : Field} (ho : Domain Ω)
    (sm : SmoothNear (closure Ω) X) (compact : IsCompact S) (inside : S⊆Ω) :
    ∃ Y : Field, ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧ ∀ x∈S, Y =ᶠ[𝓝 x] X := by
  have dis : Disjoint Ωᶜ S := disjoint_left.mpr fun _ hx hs => hx (inside hs)
  obtain ⟨χ,h0,h1,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ,V) ho.isOpen.isClosed_compl compact.isClosed dis
  let Y := fun x : V => χ x • X x
  have vanish {x : V} (hx : x∉Ω) : Y =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp h0 x hx] with y hy
    simp [Y,hy]
  refine ⟨Y,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases hx : x∈Ω
    · exact χ.contMDiff.contDiff.contDiffAt.smul (smoothAt_of_near sm (subset_closure hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (vanish hx)
  · apply HasCompactSupport.intro ho.bounded.isCompact_closure
    intro x hx
    exact (vanish (fun hΩ => hx (subset_closure hΩ))).self_of_nhds
  · intro x hx
    filter_upwards [eventually_nhdsSet_iff_forall.mp h1 x hx] with y hy
    simp [Y,hy]

private theorem preserves_level {Ω : Set V} {B X Y : Field} {p ψ : Scalar} {c : ℝ}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) (F : GlobalFlow Y)
    (S : Set V) (closed : IsClosed S) (inside : S⊆Ω)
    (level : ∀ x∈S,ψ x=c) (full : ∀ x∈Ω, ψ x=c → x∈S)
    (germ : ∀ x∈S, Y =ᶠ[𝓝 x] X) (tangent : ∀ x∈Ω, fderiv ℝ ψ x (X x)=0) :
    ∀ t : ℝ, MapsTo (F.atTime t) S S := by
  intro t x hx
  let γ := fun s => F.atTime s x
  have d (s : ℝ) : HasDerivAt γ (Y (γ s)) s := F.velocity x s
  have con : Continuous γ := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  let T := γ ⁻¹' S
  have ct : IsClosed T := closed.preimage con
  have opent : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have ma : γ a∈S := ha
    have near : ∀ᶠ s in 𝓝 a, γ s∈Ω ∧ Y (γ s)=X (γ s) :=
      con.continuousAt.tendsto.eventually (inter_mem (ho.isOpen.mem_nhds (inside ma)) (germ _ ma))
    obtain ⟨r,pos,ball⟩ := Metric.mem_nhds_iff.mp near
    have zero (s : ℝ) (hs : s∈Metric.ball a r) : HasDerivAt (ψ ∘ γ) 0 s := by
      obtain ⟨ins,eq⟩ := ball hs
      have hsψ := (smoothAt_of_near hf.smoothFlux (subset_closure ins)).differentiableAt (by simp)
      simpa only [eq,tangent _ ins] using hsψ.hasFDerivAt.comp_hasDerivAt s (d s)
    filter_upwards [ball_mem_nhds a pos] with s hs
    have h := (convex_ball a r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun _ => 0) (fun q hq => (zero q hq).hasDerivWithinAt) (C:=0) (fun _ _ => by simp)
      (mem_ball_self pos) hs
    have same : ψ (γ s)=ψ (γ a) := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
    exact full _ (ball hs).1 (same.trans (level _ ma))
  have all : T=univ := (show IsClopen T from ⟨ct,opent⟩).eq_univ ⟨0,by simpa [T,γ,F.zero] using hx⟩
  exact (show t∈T from all ▸ mem_univ t)

/-- For one original interior regular flux value, the two extensions agree as
ambient germs on the *whole* surface, and both complete flows preserve it. -/
theorem physical_field_pair_complete {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (iz : z∈Ω) (rz : grad ψ z≠0) :
    let S := {x∈closure Ω | ψ x=ψ z}
    ∃ X Y : Field, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧
      (∀ x∈S, X =ᶠ[𝓝 x] B ∧ Y =ᶠ[𝓝 x] u) ∧
      ∃ (FB : GlobalFlow X) (FU : GlobalFlow Y),
        (∀ t, MapsTo (FB.atTime t) S S) ∧ ∀ t, MapsTo (FU.atTime t) S S := by
  classical
  let S := {x∈closure Ω | ψ x=ψ z}
  obtain ⟨a,b,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
  have nb : ψ z≠b := fun eq => ((ends z (subset_closure iz)).2.1.mp eq).2
    (by simpa only [ho.isOpen.interior_eq] using iz)
  have na : ψ z≠a := fun eq => rz ((ends _ (subset_closure iz)).1.mp eq)
  have inside : S⊆Ω := by
    intro x hx
    by_contra out
    have fr : x∈frontier Ω := ⟨hx.1,by simpa only [ho.isOpen.interior_eq] using out⟩
    exact nb (hx.2.symm.trans ((ends _ hx.1).2.1.mpr fr))
  have compact : IsCompact S := by
    let m := closure Ω
    let f := m.restrict ψ
    have cf : Continuous f := continuousOn_iff_continuous_restrict.mp
      (fun y hy => (smoothAt_of_near hq.flux.smoothFlux hy).continuousAt.continuousWithinAt)
    letI : CompactSpace m := isCompact_iff_compactSpace.mp ho.bounded.isCompact_closure
    have cc := (isClosed_singleton (x:=ψ z)).preimage cf |>.isCompact.image (continuous_subtype_val (p:=fun y => y∈m))
    have eq : Subtype.val '' (f ⁻¹' {ψ z})=S := by
      ext x; constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩
      · rintro ⟨hx,hf⟩; exact ⟨⟨x,hx⟩,hf,rfl⟩
    exact eq ▸ cc
  obtain ⟨X,sx,cx,gx⟩ := extend_near_compact ho he.smoothB compact inside
  obtain ⟨Y,sy,cy,gy⟩ := extend_near_compact ho hq.smoothU compact inside
  obtain ⟨FB⟩ := global_flow_compact sx cx
  obtain ⟨FU⟩ := global_flow_compact sy cy
  have full : ∀ x∈Ω, ψ x=ψ z → x∈S := fun x hx eq => ⟨subset_closure hx,eq⟩
  refine ⟨X,Y,sx,cx,sy,cy,fun x hx => ⟨gx x hx,gy x hx⟩,FB,FU,?_,?_⟩
  · exact preserves_level ho hq.flux FB S compact.isClosed inside (fun _ h => h.2) full gx
      (fun x hx => (eval_grad _ _ _).symm.trans (hq.flux.fieldTangent x hx))
  · apply preserves_level ho hq.flux FU S compact.isClosed inside (fun _ h => h.2) full gy
    intro x hx
    rw [←eval_grad,←hq.crossEq x hx]
    exact dot_cross_self _ _

#print axioms physical_field_pair_complete
end QSR.CommutingFlows
