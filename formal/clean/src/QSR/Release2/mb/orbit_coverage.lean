import QSR.Release2.mb.orbit_generator
import QSR.Release2.mb.orbit_velocity

/-! A two-time flow gives a nondegenerate seed on every magnetic trajectory. -/
noncomputable section
namespace QSR.MagneticOrbit
open QSR.LocalJet QSR.Target QSR.FluxTransport Set Filter Matrix
open scoped Topology ContDiff

/-- On a connected regular level, every magnetic orbit has a nondegenerate
seed once one point does. No rotation number or period enters the statement. -/
theorem strongQS_component_magnetic_coverage {Ω S : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (inside : S ⊆ Ω) (regular : ∀ x ∈ S, grad ψ x ≠ 0)
    (level : ∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y) (connected : IsPreconnected S)
    (flow : ℝ × ℝ → S → S) (idFlow : ∀ x, flow 0 x=x)
    (plus : ∀ q r x, flow (q+r) x=flow q (flow r x))
    (velocity : ∀ x : S, HasStrictFDerivAt (fun v : V => (flow (v 1,v 2) x : V))
      (orbitPlane (B x) (u x)) 0)
    (mag : ∀ (x : S) t, HasDerivAt (fun s => (flow (s,0) x : V)) (B (flow (t,0) x)) t)
    (gen : ∀ (x : S) t, HasDerivAt (fun s => (flow (0,s) x : V)) (u (flow (0,t) x)) t)
    (z : S) (mark : tokamakGeneratorDot B u z * alongB B z ≠ 0) (x : S) :
    ∃ (y : S) (t : ℝ) (γ : ℝ → V),
      tokamakGeneratorDot B u y * alongB B y ≠ 0 ∧ γ 0=y ∧ γ t=x ∧
      (∀ s, γ s ∈ S) ∧ ∀ s, HasDerivAt γ (B (γ s)) s := by
  obtain ⟨⟨s,t⟩,hit⟩ := strongQS_orbit_transitive hq inside regular level connected flow idFlow plus velocity z x
  let y := flow (0,t) z
  have zero (a : S) : flow (0,0) a=a := idFlow a
  have vals := strongQS_generator_segment_factors ho he hq (I:=univ) convex_univ
    (γ:=fun r => (flow (0,r) z : V)) (fun r _ => inside (flow (0,r) z).2)
    (fun r _ => gen z r) (s:=0) (t:=t) (mem_univ _) (mem_univ _)
  dsimp only at vals
  rw [zero] at vals
  have valid : tokamakGeneratorDot B u y * alongB B y ≠ 0 := by
    dsimp only [y]; rwa [vals.1,vals.2]
  refine ⟨y,s,fun r => flow (r,0) y,valid,congrArg Subtype.val (zero _),?_,fun r => (flow (r,0) y).2,mag _⟩
  have eq : flow (s,0) y=x := by
    simpa [y,←plus] using hit
  exact congrArg Subtype.val eq

/-- The remaining ODE construction, expressed on the original level itself.
No regularity in initial position, return map, periodicity, density, joint
differentiability, or transitivity is included in this data. -/
structure CompleteMagneticGeneratorFlows (S : Set V) (B u : Field) where
  magnetic : ℝ → S → S
  generator : ℝ → S → S
  magnetic_zero : ∀ x, magnetic 0 x=x
  generator_zero : ∀ x, generator 0 x=x
  magnetic_add : ∀ s t x, magnetic (s+t) x=magnetic s (magnetic t x)
  generator_add : ∀ s t x, generator (s+t) x=generator s (generator t x)
  commute : ∀ s t x, magnetic s (generator t x)=generator t (magnetic s x)
  magnetic_ode : ∀ (x : S) t, HasDerivAt (fun s => (magnetic s x : V)) (B (magnetic t x)) t
  generator_ode : ∀ (x : S) t, HasDerivAt (fun s => (generator s x : V)) (u (generator t x)) t

/-- A compact connected regular original flux component with complete
commuting flows has a nondegenerate point on every magnetic orbit, including
closed rational orbits. The witness is an honest entire integral curve. -/
theorem strongQS_every_magnetic_orbit_hits {Ω S : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (inside : S ⊆ Ω) (regular : ∀ x ∈ S, grad ψ x ≠ 0)
    (level : ∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y) (connected : IsPreconnected S) (compact : IsCompact S)
    (flows : CompleteMagneticGeneratorFlows S B u)
    (z : S) (mark : tokamakGeneratorDot B u z * alongB B z ≠ 0) (x : S) :
    ∃ (y : S) (t : ℝ) (γ : ℝ → V), tokamakGeneratorDot B u y * alongB B y ≠ 0 ∧
      γ 0=y ∧ γ t=x ∧ (∀ s, γ s ∈ S) ∧ ∀ s, HasDerivAt γ (B (γ s)) s := by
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
  have cu (a : V) (ha : a ∈ S) := (smoothAt_of_near hq.smoothU (subset_closure (inside ha))).continuousAt
  obtain ⟨b₀,hb⟩ := compact.exists_bound_of_continuousOn (fun a ha => (cb a ha).continuousWithinAt)
  obtain ⟨u₀,hu⟩ := compact.exists_bound_of_continuousOn (fun a ha => (cu a ha).continuousWithinAt)
  let M := max 0 (max b₀ u₀)
  apply strongQS_component_magnetic_coverage ho he hq inside regular level connected F one plus _
    (fun a t => mag a t 0) (fun a t => gen a 0 t) z mark x
  intro a
  apply physical_orbit_velocity (f:=fun v => (F v a : V)) (a:V) (congrArg Subtype.val (one a)) (mag a) (gen a) (cb _ a.2) (cu _ a.2) M (le_max_left ..)
  intro v
  exact ⟨(hb _ (F v a).2).trans ((le_max_left ..).trans (le_max_right ..)),
         (hu _ (F v a).2).trans ((le_max_right ..).trans (le_max_right ..))⟩

#print axioms strongQS_every_magnetic_orbit_hits

#print axioms strongQS_component_magnetic_coverage
end QSR.MagneticOrbit
