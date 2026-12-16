import QSR.Release2.mb.level_retraction

noncomputable section
namespace QSR.Target
open QSR.LocalJet Set Filter Function
open scoped Topology ContDiff

/-- Every whole regular interior flux surface of a Revision 4 input is path
connected. The orbit type on that surface is unrestricted. The circle
hypothesis is unnecessary for this part of the propagation argument. -/
theorem strongQS_regular_flux_surface_pathConnected {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (inside : z∈Ω) (regular : grad ψ z≠0) :
    IsPathConnected {x ∈ closure Ω | ψ x=ψ z} := by
  classical
  let D := {x∈Ω | grad ψ x≠0}
  have md : z∈D := ⟨inside,regular⟩
  obtain ⟨γ,pa,_,crit,_⟩ := hq.flux.axis
  have deq : D=Ω \ range γ := by
    ext x
    constructor
    · rintro ⟨h,n⟩; exact ⟨h,fun e => n ((crit _ (subset_closure h)).mpr e)⟩
    · rintro ⟨h,n⟩; exact ⟨h,fun e => n ((crit _ (subset_closure h)).mp e)⟩
  have od : IsOpen D := deq ▸ ho.isOpen.sdiff (compact_axis_range pa).isClosed
  have pc := od.isConnected_iff_isPathConnected.mp (strongQS_regular_region_connected ho he hq)
  obtain ⟨a,b,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
  have strict {x : V} (m : x∈D) : min a b < ψ x ∧ ψ x < max a b := by
    obtain ⟨ax,wall,between⟩ := ends x (subset_closure m.1)
    have na : ψ x≠a := fun e => m.2 (ax.mp e)
    have nb : ψ x≠b := fun e => (wall.mp e).2 (by simpa only [ho.isOpen.interior_eq] using m.1)
    rcases le_total a b with ord|ord
    · simpa [min_eq_left ord,max_eq_right ord] using
        (show a<ψ x ∧ ψ x<b from ⟨lt_of_le_of_ne (min_eq_left ord ▸ between.1) na.symm,
          lt_of_le_of_ne (max_eq_right ord ▸ between.2) nb⟩)
    · simpa [min_eq_right ord,max_eq_left ord] using
        (show b<ψ x ∧ ψ x<a from ⟨lt_of_le_of_ne (min_eq_right ord ▸ between.1) nb.symm,
          lt_of_le_of_ne (max_eq_left ord ▸ between.2) na⟩)
  have excludes {v : ℝ} (h : min a b<v ∧ v<max a b) : v≠a ∧ v≠b := by
    rcases le_total a b with ord|ord
    · rw [min_eq_left ord,max_eq_right ord] at h; exact ⟨h.1.ne',h.2.ne⟩
    · rw [min_eq_right ord,max_eq_left ord] at h; exact ⟨h.2.ne,h.1.ne'⟩
  have inD {x : V} (hx : x∈closure Ω) (v : min a b<ψ x ∧ ψ x<max a b) : x∈D := by
    obtain ⟨na,nb⟩ := excludes v
    have hω : x∈Ω := by
      by_contra out
      have fr : x∈frontier Ω := ⟨hx,by simpa only [ho.isOpen.interior_eq] using out⟩
      exact nb ((ends x hx).2.1.mpr fr)
    exact ⟨hω,fun e => na ((ends x hx).1.mpr e)⟩
  let S := {x∈closure Ω | ψ x=ψ z}
  refine ⟨z,⟨subset_closure inside,rfl⟩,?_⟩
  intro y my
  have yreg := inD my.1 (my.2 ▸ strict md)
  obtain ⟨path,inreg⟩ := pc.joinedIn z md y yreg
  have pathReg : range path ⊆ D := range_subset_iff.mpr inreg
  have cs : ContinuousOn ψ (range path) := fun x mx =>
    (smoothAt_of_near hq.flux.smoothFlux (subset_closure (pathReg mx).1)).continuousAt.continuousWithinAt
  have komp := isCompact_range path.continuous
  obtain ⟨low,ilow,lowBound⟩ := komp.exists_isMinOn (range_nonempty path) cs
  obtain ⟨high,ihigh,highBound⟩ := komp.exists_isMaxOn (range_nonempty path) cs
  have band {x : V} (hx : x∈range path) : ψ x∈Icc (ψ low) (ψ high) := ⟨lowBound hx,highBound hx⟩
  have bandReg (x : V) (hx : x∈closure Ω) (v : ψ x∈Icc (ψ low) (ψ high)) : x∈Ω ∧ grad ψ x≠0 :=
    inD hx ⟨(strict (pathReg ilow)).1.trans_le v.1,v.2.trans_lt (strict (pathReg ihigh)).2⟩
  have start : z∈range path := ⟨0,path.source⟩
  have finish : y∈range path := ⟨1,path.target⟩
  let K := {x∈closure Ω | ψ x∈Icc (ψ low) (ψ high)}
  have inBand : range path ⊆ K := fun x mx => ⟨subset_closure (pathReg mx).1,band mx⟩
  obtain ⟨R,rc,values,fix⟩ := regular_flux_compact_band_retraction ho hq.flux (band start) bandReg
  have rz := fix z (inBand start) rfl
  have ry := fix y (inBand finish) my.2
  have lifted : JoinedIn S (R z) (R y) := by
    refine ⟨path.map' (rc.mono inBand),fun t => ?_⟩
    have v := values (path t) (inBand (mem_range_self t))
    exact ⟨subset_closure v.1,v.2⟩
  rwa [rz,ry] at lifted

#print axioms strongQS_regular_flux_surface_pathConnected
end QSR.Target
