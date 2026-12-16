import QSR.RankNecessity
import QSR.TokamakRegularInterface

/-! Magnetic orbits can be seeded by the given strong-QS generator. -/
noncomputable section
namespace QSR.MagneticOrbit
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped Topology ContDiff

/-- Both crossing factors are first integrals of the original generator. -/
theorem strongQS_generator_crossing_factors {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ Ω) :
    fderiv ℝ (tokamakGeneratorDot B u) x (u x) = 0 ∧ fderiv ℝ (alongB B) x (u x) = 0 := by
  refine ⟨?_,(generator_invariants ho he hq hx).2.1⟩
  have cov := hq.covectorEq x hx
  have d := congrArg (fun v => u x ⬝ᵥ v) cov
  simpa only [tokamakGeneratorDot,dotProduct_add,dot_cross_self,zero_add,dotProduct_zero,eval_grad] using d

/-- On any generator segment (in either direction), both physical factors have
exactly the same endpoint values, without a nonvanishing or regularity assumption. -/
theorem strongQS_generator_segment_factors {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {I : Set ℝ} (cv : Convex ℝ I) {γ : ℝ → V} (inside : ∀ t ∈ I, γ t ∈ Ω)
    (ode : ∀ t ∈ I, HasDerivAt γ (u (γ t)) t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    tokamakGeneratorDot B u (γ t) = tokamakGeneratorDot B u (γ s) ∧
    alongB B (γ t) = alongB B (γ s) := by
  have constant {f : Scalar} (smooth : ∀ t ∈ I, DifferentiableAt ℝ f (γ t))
      (inf : ∀ t ∈ I, fderiv ℝ f (γ t) (u (γ t)) = 0) : f (γ t) = f (γ s) := by
    have h (q : ℝ) (m : q ∈ I) : HasDerivAt (f ∘ γ) 0 q :=
      inf q m ▸ (smooth q m).hasFDerivAt.comp_hasDerivAt q (ode q m)
    have bound := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f ∘ γ) (f' := fun _ => 0)
      (fun q hq => (h q hq).hasDerivWithinAt) (C:=0) (fun _ _ => by simp) hs ht
    simpa [← dist_eq_norm] using bound
  have sb (q : ℝ) (m : q ∈ I) := smoothAt_of_near he.smoothB (subset_closure (inside q m))
  have su (q : ℝ) (m : q ∈ I) := smoothAt_of_near hq.smoothU (subset_closure (inside q m))
  constructor
  · apply constant (fun q m => ((dotCLM.contDiff.contDiffAt.comp (γ q) (su q m)).clm_apply (sb q m)).differentiableAt (by simp))
    exact fun q m => (strongQS_generator_crossing_factors ho he hq (inside q m)).1
  · apply constant (fun q m => ((data_smooth (sb q m)).2.1.differentiableAt (by simp)))
    exact fun q m => (strongQS_generator_crossing_factors ho he hq (inside q m)).2

#print axioms strongQS_generator_crossing_factors
#print axioms strongQS_generator_segment_factors
end QSR.MagneticOrbit
