import QSR.Release2.mb.commuting_physical
import QSR.Release2.mb.magnetic_flow
import QSR.Release2.mb.orbit_coverage
import QSR.Release2.mb.level_surface
import QSR.Release2.ma.t2_regular_crossing

noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.MagneticOrbit Set Filter Matrix
open scoped Topology

/-- The same open zero germ at any time on an entire regular magnetic line,
of arbitrary rotation number and in either direction of time. -/
theorem strongQS_magnetic_line_zero_germ {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (v o : V) {γ : ℝ → V} (ins : ∀ t, γ t∈Ω ∧ grad ψ (γ t)≠0)
    (ode : ∀ t, HasDerivAt γ (B (γ t)) t) (s t : ℝ)
    (good : {x : V | variation (K v o) B x=0 ∧ act (K v o) ψ x=0}∈𝓝 (γ s)) :
    {x : V | variation (K v o) B x=0 ∧ act (K v o) ψ x=0}∈𝓝 (γ t) := by
  let T := fun r : ℝ => t+r*(s-t)
  have deriv (r : ℝ) : HasDerivAt T (s-t) r := by
    simpa [T] using (((hasDerivAt_id r).mul_const (s-t)).const_add t)
  have path (r : ℝ) : HasDerivAt (γ ∘ T) ((s-t) • B ((γ ∘ T) r)) r :=
    (ode (T r)).scomp r (deriv r)
  have e0 : T 0=t := by simp [T]
  have e1 : T 1=s := by dsimp [T]; ring
  have h := strongQS_magnetic_arc_zero_germ ho he hq v o (γ:=γ ∘ T) (a:=0) (b:=1) (m:=s-t)
    (by norm_num) (fun q _ => (path q).continuousAt.continuousWithinAt)
    (fun q _ => ins (T q)) (fun q _ => path q) (by simpa only [Function.comp_apply,e1] using good)
  simpa only [Function.comp_apply,e0] using h

/-- The regular first-front crossing covers its entire compact level once
the two complete physical flows on that level have been constructed. -/
theorem strongQS_regular_surface_of_complete_flows {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (v o : V) {α : ℝ} {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (offAxis : 0 < |ψ z-α|)
    (lower : ∀ y∈closure Ω, |ψ y-α| < |ψ z-α| →
      {x : V | variation (K v o) B x=0 ∧ act (K v o) ψ x=0}∈𝓝 y)
    (trans : (B z ⬝ᵥ u z)*alongB B z≠0)
    (lev : {x∈closure Ω | ψ x=ψ z}⊆Ω)
    (reg : ∀ x∈{x∈closure Ω | ψ x=ψ z}, grad ψ x≠0)
    (compact : IsCompact {x∈closure Ω | ψ x=ψ z})
    (flows : CompleteMagneticGeneratorFlows {x∈closure Ω | ψ x=ψ z} B u) :
    ∀ x∈closure Ω, ψ x=ψ z →
      {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0}∈𝓝 x := by
  intro x hx equality
  let S := {x∈closure Ω | ψ x=ψ z}
  have marked : z ∈ S := ⟨subset_closure inside,rfl⟩
  have test : x ∈ S := ⟨hx,equality⟩
  have prod : tokamakGeneratorDot B u z*alongB B z≠0 := by
    simpa only [tokamakGeneratorDot,dotProduct_comm (u z)] using trans
  obtain ⟨y,t,γ,hit,atZero,atTime,onS,ode⟩ := strongQS_every_magnetic_orbit_hits ho he hq
    lev reg (fun _ i _ j => i.2.trans j.2.symm)
    (strongQS_regular_flux_surface_pathConnected ho he hq inside regular).isConnected.isPreconnected
    compact flows ⟨z,marked⟩ prod ⟨x,test⟩
  have yz := y.property.2
  have nz : (B y ⬝ᵥ u y)*alongB B y≠0 := by simpa only [tokamakGeneratorDot,dotProduct_comm (u y)] using hit
  have germ := strongQS_transverse_regular_crossing ho he hq v o (α:=α) (lev y.2) (reg y y.2)
    (yz.symm ▸ offAxis) (fun q hq' h => lower _ hq' (by simpa only [yz] using h)) nz
  have h := strongQS_magnetic_line_zero_germ ho he hq v o (γ:=γ)
    (fun t => ⟨lev (onS t),reg _ (onS t)⟩) ode 0 t (atZero.symm ▸ germ)
  have endEq : γ t=x := atTime
  rwa [endEq] at h

/-- The compact interior regular level geometry follows from the original endpoints. -/
theorem tokamak_regular_level_geometry {Ω : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) {z : V} (iz : z∈Ω) (rz : grad ψ z≠0) :
    let S := {x∈closure Ω | ψ x=ψ z}
    IsCompact S ∧ S⊆Ω ∧ ∀ x∈S, grad ψ x≠0 := by
  classical
  let S := {x∈closure Ω | ψ x=ψ z}
  obtain ⟨a,b,_,ends⟩ := tokamak_flux_endpoints ho hf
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
      (fun y hy => (smoothAt_of_near hf.smoothFlux hy).continuousAt.continuousWithinAt)
    letI : CompactSpace m := isCompact_iff_compactSpace.mp ho.bounded.isCompact_closure
    have cc := (isClosed_singleton (x:=ψ z)).preimage cf |>.isCompact.image (continuous_subtype_val (p:=fun y => y∈m))
    have eq : Subtype.val '' (f ⁻¹' {ψ z})=S := by
      ext x; constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩
      · rintro ⟨hx,hf⟩; exact ⟨⟨x,hx⟩,hf,rfl⟩
    exact eq ▸ cc
  exact ⟨compact,inside,fun x hx v => na (hx.2.symm.trans ((ends _ hx.1).1.mpr v))⟩

/-- M-b: every point on the full physical level has a two-sided zero
neighbourhood if one point is transverse to the first front. -/
theorem strongQS_regular_front_whole_surface {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (v o : V) {α : ℝ} {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (offAxis : 0 < |ψ z-α|)
    (lower : ∀ y∈closure Ω, |ψ y-α| < |ψ z-α| →
      {x : V | variation (K v o) B x=0 ∧ act (K v o) ψ x=0}∈𝓝 y)
    (trans : (B z ⬝ᵥ u z)*alongB B z≠0) :
    ∀ x∈closure Ω, ψ x=ψ z →
      {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0}∈𝓝 x := by
  obtain ⟨compact,int,reg⟩ := tokamak_regular_level_geometry ho hq.flux inside regular
  obtain ⟨flows⟩ := QSR.CommutingFlows.strongQS_regular_surface_commuting_flows ho he hq inside regular
  exact strongQS_regular_surface_of_complete_flows ho he hq v o inside regular offAxis lower trans int reg compact flows

#print axioms tokamak_regular_level_geometry
#print axioms strongQS_regular_front_whole_surface
#print axioms strongQS_magnetic_line_zero_germ
#print axioms strongQS_regular_surface_of_complete_flows
end QSR.Target
