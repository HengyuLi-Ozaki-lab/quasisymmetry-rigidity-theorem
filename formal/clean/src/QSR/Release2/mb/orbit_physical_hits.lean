import QSR.Release2.mb.commuting_physical
import QSR.Release2.mb.level_surface

/-! Orbitwise hitting on the entire physical flux level with no flow hypothesis. -/
noncomputable section
namespace QSR.MagneticOrbit
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.CommutingFlows Set Matrix
open scoped Topology ContDiff

/-- One nondegenerate point on the flux level of any original regular interior
point gives a nondegenerate seed on every magnetic orbit of that entire level. -/
theorem strongQS_every_physical_magnetic_orbit_hits {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (mark : ∃ y∈closure Ω, ψ y=ψ z ∧ (B y ⬝ᵥ u y)*alongB B y≠0)
    {x : V} (hx : x∈closure Ω) (level : ψ x=ψ z) :
    ∃ (t : ℝ) (γ : ℝ → V), (B (γ 0) ⬝ᵥ u (γ 0))*alongB B (γ 0)≠0 ∧
      γ t=x ∧ (∀ s, γ s∈Ω ∧ ψ (γ s)=ψ z) ∧ ∀ s, HasDerivAt γ (B (γ s)) s := by
  let S := {y ∈ closure Ω | ψ y=ψ z}
  obtain ⟨a,b,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
  have nb : ψ z≠b := fun eq => ((ends z (subset_closure inside)).2.1.mp eq).2
    (by simpa only [ho.isOpen.interior_eq] using inside)
  have na : ψ z≠a := fun eq => regular ((ends _ (subset_closure inside)).1.mp eq)
  have ins {y : V} (m : y∈S) : y∈Ω := by
    by_contra out
    have fr : y∈frontier Ω := ⟨m.1,by simpa only [ho.isOpen.interior_eq] using out⟩
    exact nb (m.2.symm.trans ((ends _ m.1).2.1.mpr fr))
  have reg (y : V) (m : y∈S) : grad ψ y≠0 := fun h => na (m.2.symm.trans ((ends _ m.1).1.mpr h))
  have compact : IsCompact S := by
    let A := closure Ω
    let f := A.restrict ψ
    have cf : Continuous f := continuousOn_iff_continuous_restrict.mp
      (fun y hy => (smoothAt_of_near hq.flux.smoothFlux hy).continuousAt.continuousWithinAt)
    letI : CompactSpace A := isCompact_iff_compactSpace.mp ho.bounded.isCompact_closure
    have cc := (isClosed_singleton (x:=ψ z)).preimage cf |>.isCompact.image (continuous_subtype_val (p:=fun y => y∈A))
    have eq : Subtype.val '' (f ⁻¹' {ψ z})=S := by
      ext y; constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩
      · rintro ⟨m,h⟩; exact ⟨⟨y,m⟩,h,rfl⟩
    exact eq ▸ cc
  obtain ⟨y,ym,yl,hit⟩ := mark
  obtain ⟨flow⟩ := strongQS_regular_surface_commuting_flows ho he hq inside regular
  have valid : tokamakGeneratorDot B u y*alongB B y≠0 := by
    simpa only [tokamakGeneratorDot,dotProduct_comm (u y)] using hit
  obtain ⟨seed,t,γ,nz,start,finish,stays,ode⟩ := strongQS_every_magnetic_orbit_hits ho he hq
    (S:=S) (fun _ m => ins m) reg (fun _ m _ n => m.2.trans n.2.symm)
    (strongQS_regular_flux_surface_pathConnected ho he hq inside regular).isConnected.isPreconnected
    compact flow ⟨y,ym,yl⟩ valid ⟨x,hx,level⟩
  refine ⟨t,γ,?_,finish,fun s => ⟨ins (stays s),(stays s).2⟩,ode⟩
  simpa only [start,tokamakGeneratorDot,dotProduct_comm (B _)] using nz

#print axioms strongQS_every_physical_magnetic_orbit_hits
end QSR.MagneticOrbit
