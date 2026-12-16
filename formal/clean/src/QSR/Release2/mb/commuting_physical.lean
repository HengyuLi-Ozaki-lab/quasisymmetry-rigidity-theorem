import QSR.Release2.mb.commuting_rectangle
import QSR.Release2.mb.complete_surface
import QSR.Release2.mb.orbit_coverage

/-! The original Revision 4 input supplies complete commuting flows on
each entire interior regular flux surface. -/
noncomputable section
set_option autoImplicit false
namespace QSR.CommutingFlows
open QSR.LocalJet QSR.Target QSR.MagneticOrbit Set Filter
open scoped Topology ContDiff

theorem strongQS_regular_surface_commuting_flows {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (inside : z∈Ω) (regular : grad ψ z≠0) :
    Nonempty (CompleteMagneticGeneratorFlows {x∈closure Ω | ψ x=ψ z} B u) := by
  classical
  let S := {x∈closure Ω | ψ x=ψ z}
  obtain ⟨X,Y,sx,cx,sy,cy,germ,F,G,fx,gy⟩ := physical_field_pair_complete ho he hq inside regular
  obtain ⟨_,b,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
  have nb : ψ z≠b := fun eq => ((ends z (subset_closure inside)).2.1.mp eq).2
    (by simpa only [ho.isOpen.interior_eq] using inside)
  have interior (x : V) (hx : x∈S) : x∈Ω := by
    by_contra out
    have fr : x∈frontier Ω := ⟨hx.1,by simpa only [ho.isOpen.interior_eq] using out⟩
    exact nb (hx.2.symm.trans ((ends _ hx.1).2.1.mpr fr))
  have bracket (x : V) (hx : x∈S) : fderiv ℝ Y x (X x)=fderiv ℝ X x (Y x) := by
    obtain ⟨hx',hy'⟩ := germ x hx
    rw [hx'.fderiv_eq,hy'.fderiv_eq,hx'.self_of_nhds,hy'.self_of_nhds]
    exact (sub_eq_zero.mp (interior_identities ho he hq (interior x hx)).2.1).symm
  have same := flow_rectangle F G sx sy cx cy fx gy bracket
  let m (t : ℝ) (x : S) : S := ⟨F.atTime t x,fx t x.2⟩
  let n (t : ℝ) (x : S) : S := ⟨G.atTime t x,gy t x.2⟩
  refine ⟨⟨m,n,fun x => Subtype.ext (F.zero _),fun x => Subtype.ext (G.zero _),
    fun s t x => Subtype.ext (F.add _ s t).symm,fun s t x => Subtype.ext (G.add _ s t).symm,
    fun s t x => Subtype.ext (same _ x.2 s t),?_,?_⟩⟩
  · intro x t
    exact (germ _ (fx t x.2)).1.self_of_nhds ▸ F.velocity x t
  · intro x t
    exact (germ _ (gy t x.2)).2.self_of_nhds ▸ G.velocity x t

#print axioms strongQS_regular_surface_commuting_flows
end QSR.CommutingFlows
