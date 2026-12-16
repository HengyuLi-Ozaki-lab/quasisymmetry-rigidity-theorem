import QSR.Release2.a3_turn.turn_transport

noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.MagneticOrbit QSR.CommutingFlows QSR.FluxTransport
open QSR.RotationVariation QSR.Rotation Set Filter Matrix
open scoped Topology ContDiff
open private extend_near_compact from QSR.Release2.mb.complete_surface

/-- Complete original-field arcs between any two points of a regular level,
first along the generator, then along the magnetic field. -/
theorem regular_level_arcs {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V}
    (iy : y∈Ω) (ry : grad ψ y≠0) {d : V} (dc : d∈closure Ω) (dy : ψ d=ψ y) :
    let S := {x∈closure Ω | ψ x=ψ y}
    ∃ (s t : ℝ) (η γ : ℝ→V),η 0=y ∧ γ 0=η s ∧ γ t=d ∧
      (∀ r,η r∈S) ∧ (∀ r,HasDerivAt η (u (η r)) r) ∧
      (∀ r,γ r∈S) ∧ ∀ r,HasDerivAt γ (B (γ r)) r := by
  intro S
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  obtain ⟨flows⟩ := strongQS_regular_surface_commuting_flows dom he qs iy ry
  let F (v : ℝ×ℝ) (a : S) := flows.magnetic v.1 (flows.generator v.2 a)
  have one (a : S) : F 0 a=a := by simp [F,flows.magnetic_zero,flows.generator_zero]
  have plus (s t : ℝ×ℝ) (a : S) : F (s+t) a=F s (F t a) := by
    simp only [F,Prod.fst_add,Prod.snd_add,flows.magnetic_add,flows.generator_add]
    rw [flows.commute t.1 s.2]
  have mag (a : S) (s t : ℝ) : HasDerivAt (fun r => (F (r,t) a : V)) (B (F (s,t) a)) s :=
    flows.magnetic_ode (flows.generator t a) s
  have gen (a : S) (s t : ℝ) : HasDerivAt (fun r => (F (s,r) a : V)) (u (F (s,t) a)) t := by
    simpa only [F,flows.commute] using flows.generator_ode (flows.magnetic s a) t
  have cb (a : V) (ha : a ∈ S) := (smoothAt_of_near he.smoothB (subset_closure (inside ha))).continuousAt
  have cu (a : V) (ha : a ∈ S) := (smoothAt_of_near qs.smoothU (subset_closure (inside ha))).continuousAt
  obtain ⟨b₀,hb⟩ := compact.exists_bound_of_continuousOn (fun a ha => (cb a ha).continuousWithinAt)
  obtain ⟨u₀,hu⟩ := compact.exists_bound_of_continuousOn (fun a ha => (cu a ha).continuousWithinAt)
  let K := max 0 (max b₀ u₀)
  have derivative (a : S) := physical_orbit_velocity (f:=fun v => (F v a : V)) (a:V)
    (congrArg Subtype.val (one a)) (mag a) (gen a) (cb _ a.2) (cu _ a.2) K (le_max_left ..)
    (fun v => ⟨(hb _ (F v a).2).trans ((le_max_left ..).trans (le_max_right ..)),
       (hu _ (F v a).2).trans ((le_max_right ..).trans (le_max_right ..))⟩)
  let start : S := ⟨y,subset_closure iy,rfl⟩
  let dest : S := ⟨d,dc,dy⟩
  obtain ⟨⟨t,s⟩,hit⟩ := strongQS_orbit_transitive qs inside regular
    (fun _ i _ j => i.2.trans j.2.symm)
    (strongQS_regular_flux_surface_pathConnected dom he qs iy ry).isConnected.isPreconnected F one plus derivative start dest
  let w := flows.generator s start
  have orig : (flows.generator 0 start : V)=y := congrArg Subtype.val (flows.generator_zero start)
  exact ⟨s,t,fun k => flows.generator k start,fun k => flows.magnetic k w,orig,
    congrArg Subtype.val (flows.magnetic_zero w),congrArg Subtype.val hit,
    fun k => (flows.generator k start).property,flows.generator_ode start,
    fun k => (flows.magnetic k w).property,flows.magnetic_ode w⟩

/-- The meeting point is selected before either coefficient value. Thus all
coframes at the mark, including coframes with arbitrarily small m, transfer
to one point on the magnetic trajectory through the indicated target. -/
theorem regular_level_cramer_route {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V}
    (iy : y∈Ω) (ry : grad ψ y≠0) {d : V} (dc : d∈closure Ω) (dy : ψ d=ψ y) :
    let S := {x∈closure Ω | ψ x=ψ y}
    ∃ (w : V) (t : ℝ) (γ : ℝ→V), w∈S ∧
      (∀ L M : ℝ,CoefficientGerm B p ψ L M y → CoefficientGerm B p ψ L M w) ∧
      γ 0=w ∧ γ t=d ∧ (∀ s,γ s∈S) ∧ ∀ s,HasDerivAt γ (B (γ s)) s := by
  obtain ⟨s,t,η,γ,η0,γ0,γt,ηS,dη,γS,dγ⟩ := regular_level_arcs dom he qs iy ry dc dy
  obtain ⟨compact,inside,_⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  refine ⟨η s,t,γ,ηS s,?_,γ0,γt,γS,dγ⟩
  intro L M h
  exact transport_along_generator dom he qs compact inside ηS dη (by simpa only [η0] using h) s

/-- Every specified complete physical magnetic trajectory on the regular level
contains a point with all the original coframe coefficients, regardless of winding. -/
theorem magnetic_line_hits_mark {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V}
    (iy : y∈Ω) (ry : grad ψ y≠0) {γ : ℝ→V}
    (onS : ∀ t,γ t∈{x∈closure Ω | ψ x=ψ y}) (ode : ∀ t,HasDerivAt γ (B (γ t)) t) :
    ∃ t : ℝ,∀ L M : ℝ,CoefficientGerm B p ψ L M y → CoefficientGerm B p ψ L M (γ t) := by
  obtain ⟨w,t,β,_,allC,β0,βt,βS,dβ⟩ := regular_level_cramer_route dom he qs iy ry (onS 0).1 (onS 0).2
  obtain ⟨compact,inside,_⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  obtain ⟨X,sx,cx,germ⟩ := extend_near_compact dom he.smoothB compact inside
  obtain ⟨K,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cx sx (by simp)
  have dγ (k : ℝ) : HasDerivAt γ (X (γ k)) k := (germ _ (onS k)).self_of_nhds.symm ▸ ode k
  have shift (k : ℝ) : HasDerivAt (fun r => β (r+t)) (X (β (k+t))) k := by
    simpa only [(germ _ (βS (k+t))).self_of_nhds] using HasDerivAt.comp_add_const k t (dβ (k+t))
  have eq := ODE_solution_unique_univ (v:=fun _ => X) (s:=fun _ => univ) (fun _ => lip.lipschitzOnWith)
    (fun k => ⟨dγ k,mem_univ _⟩) (fun k => ⟨shift k,mem_univ _⟩)
    (show γ 0=β (0+t) by simpa only [zero_add] using βt.symm)
  exact ⟨-t,by simpa only [eq,neg_add_cancel,β0] using allC⟩

/-- A local crossing consumer need only work at points carrying all the
marked coefficient values. This yields an ambient zero germ at every point
of the full physical level by magnetic propagation. -/
theorem whole_level_from_mark {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V}
    (iy : y∈Ω) (ry : grad ψ y≠0) (a o : V)
    (localCross : ∀ w∈{x∈closure Ω | ψ x=ψ y},
      (∀ L M : ℝ,CoefficientGerm B p ψ L M y → CoefficientGerm B p ψ L M w) →
      {x : V | variation (K a o) B x=0 ∧ act (K a o) ψ x=0}∈𝓝 w) :
    ∀ x∈closure Ω, ψ x=ψ y → {z : V | variation (K a o) B z=0 ∧ act (K a o) ψ z=0}∈𝓝 x := by
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  intro x xc xy
  obtain ⟨w,t,γ,ws,allC,γ0,γt,memS,ode⟩ := regular_level_cramer_route dom he qs iy ry xc xy
  have h := strongQS_magnetic_line_zero_germ dom he qs a o (γ:=γ)
    (fun s => ⟨inside (memS s),regular _ (memS s)⟩) ode 0 t (γ0 ▸ localCross w ws allC)
  exact γt ▸ h

#print axioms regular_level_cramer_route
#print axioms magnetic_line_hits_mark
#print axioms whole_level_from_mark
end QSR.FrontCramer
