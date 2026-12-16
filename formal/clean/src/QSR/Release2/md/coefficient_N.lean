import QSR.Release2.md.coefficient
import QSR.Release2.mb.stopping_orbits

noncomputable section
set_option autoImplicit false
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Matrix Set
open scoped ContDiff Topology

/-- The original (N) and the whole magnetic surface force a nonzero pairing
at every regular interior point, even on rational field lines. -/
theorem regular_pairing_ne_zero_of_N {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) :
    ∀ x∈Ω, grad ψ x≠0 → B x ⬝ᵥ u x≠0 := by
  intro x hx reg
  obtain ⟨y,hy,eqn,factor,_⟩ := condition x hx reg
  rwa [strongQS_regular_level_pairing ho he hq hx reg y hy eqn] at factor

/-- The (N) version used by M-d. Each point may supply its own scalar in the
parallelism input; the output scalar is a single nonzero real number for the
entire regular domain. -/
theorem regular_rotation_constant_of_N {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) {a o : V} (axis : a≠0)
    (comm : ∀ y∈Ω, grad ψ y≠0 → variation (K a o) B y=0)
    (parallel : ∀ y∈Ω, grad ψ y≠0 → ∃ k : ℝ, K a o y=k • u y) :
    ∃ c : ℝ, c≠0 ∧ ∀ y∈Ω, grad ψ y≠0 → K a o y=c • u y :=
  regular_rotation_constant ho he hq axis comm parallel (regular_pairing_ne_zero_of_N ho he hq condition)

#print axioms regular_pairing_ne_zero_of_N
#print axioms regular_rotation_constant_of_N
end QSR.Target
