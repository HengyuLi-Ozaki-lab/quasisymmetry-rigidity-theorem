import QSR.Release2.front_coordinates.periodic_sampling

noncomputable section
namespace QSR.FrontPeriodic
open QSR.Target QSR.LocalJet QSR.RotationVariation QSR.FluxTransport Set Filter
open scoped Topology ContDiff

/-- Changing a scalar profile by a representative equal near the physical flux value
preserves every field of the actual regular-interface certificate. -/
theorem profile_germ_congr {Ω : Set V} {B u : Field} {p ψ : Scalar} {P C D : ℝ→ℝ} {x : V}
    (h : TokamakRegularProfileAt Ω B u p ψ P C x) (same : D =ᶠ[𝓝 (ψ x)] C) :
    TokamakRegularProfileAt Ω B u p ψ P D x := by
  have e := same.self_of_nhds
  have d := same.deriv_eq
  refine ⟨h.mem,h.regular,h.pressure,h.generator.trans e.symm,h.smoothP,h.smoothC.congr_of_eventuallyEq same,h.dp,?_,?_,?_,?_⟩
  · rw [d]; exact h.dc
  · rw [d]; exact h.parallelCoeff
  · rw [d]; exact h.currentEq
  · simpa only [tokamakRegularLambda,d,e] using h.ratio

def ProfileSystem (Ω : Set V) (B u : Field) (p ψ : Scalar) (P : ℝ→ℝ) :=
  ∀ x∈Ω, grad ψ x≠0 → ∃ C : ℝ→ℝ, ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y

theorem original_profile_system {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) :
    ∃ P : ℝ→ℝ, (∀ x∈closure Ω, p x=P (ψ x)) ∧ ProfileSystem Ω B u p ψ P :=
  strongQS_regular_interface_profiles dom eq qs

/-- A genuine radial path with flux coordinate ψ(x(s))=s identifies the profile germ
returned by the original regular-level theorem with the chosen B·u trace C(s).
Every neighboring physical point inherits the certificate with that same representative. -/
theorem profile_from_radial_trace {Ω : Set V} {B u : Field} {p ψ : Scalar} {P C : ℝ→ℝ}
    (qs : StrongQS Ω B p ψ u) (sys : ProfileSystem Ω B u p ψ P)
    {x : ℝ→V} {r : ℝ} (ip : x r∈Ω) (diff : DifferentiableAt ℝ x r)
    (flux : (fun s => ψ (x s)) =ᶠ[𝓝 r] id)
    (dot : (fun s => tokamakGeneratorDot B u (x s)) =ᶠ[𝓝 r] C) :
    ∀ᶠ y in 𝓝 (x r), TokamakRegularProfileAt Ω B u p ψ P C y := by
  have sf := smoothAt_of_near qs.flux.smoothFlux (subset_closure ip)
  have dψ := sf.differentiableAt (by simp)
  have ee := flux.deriv_eq
  change deriv (ψ ∘ x) r=deriv id r at ee
  rw [(dψ.hasFDerivAt.comp_hasDerivAt r diff.hasDerivAt).deriv] at ee
  rw [(hasDerivAt_id r).deriv] at ee
  have reg : grad ψ (x r)≠0 := by
    intro zero
    rw [←eval_grad,zero,dotProduct_zero] at ee
    exact zero_ne_one ee
  obtain ⟨C₀,good⟩ := sys (x r) ip reg
  have same : C =ᶠ[𝓝 r] C₀ := by
    filter_upwards [flux,dot,diff.continuousAt.tendsto.eventually good] with s f d cert
    exact d.symm.trans (cert.generator.trans (congrArg C₀ f))
  have xψ : ψ (x r)=r := flux.self_of_nhds
  have back : Tendsto ψ (𝓝 (x r)) (𝓝 r) := by simpa only [xψ] using sf.continuousAt.tendsto
  filter_upwards [good,back.eventually same.eventually_nhds] with y cert germ
  exact profile_germ_congr cert germ

#print axioms profile_germ_congr
#print axioms original_profile_system
#print axioms profile_from_radial_trace
end QSR.FrontPeriodic
