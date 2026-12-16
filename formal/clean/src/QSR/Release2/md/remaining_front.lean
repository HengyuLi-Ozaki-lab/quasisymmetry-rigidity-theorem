import QSR.Release2.md.obstruction_level

/-! An exact local-to-global characterization for closed-domain invariance of
the canonical rotation. All quantifiers retain the original smooth fields. -/
noncomputable section
set_option autoImplicit false
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.Rotation QSR.RotationVariation Set Filter Matrix
open scoped Topology

/-- Closed-domain rotational invariance is equivalent to two-sided
continuation at every marked point of an interior degenerate regular level
whose entire strict inner region already has open symmetry germs. -/
theorem strongQS_circular_invariance_iff_degenerate_front_extension
    {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (axis : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    let G := {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0}
    (∀ y∈closure Ω, variation (K v o) B y=0 ∧ act (K v o) ψ y=0) ↔
      ∀ a : ℝ, (∀ y∈closure Ω, grad ψ y=0 → ψ y=a) → ∀ w∈Ω, grad ψ w≠0 →
        0 < |ψ w-a| → (∀ y∈closure Ω, |ψ y-a| < |ψ w-a| → G∈𝓝 y) →
        let S := {y∈closure Ω | ψ y=ψ w}
        ((∀ y∈S, B y ⬝ᵥ u y=0) ∨ ∀ y∈S, strength B y=strength B w) → G∈𝓝 w := by
  intro G
  constructor
  · intro invariant _ _ w hw _ _ _ _ _
    filter_upwards [ho.isOpen.mem_nhds hw] with y hy
    exact invariant y (subset_closure hy)
  · intro extend
    classical
    by_contra! fails
    obtain ⟨x,hx,no⟩ := fails
    have fail : ∃ y∈closure Ω, variation (K v o) B y≠0 ∨ act (K v o) ψ y≠0 := by
      by_cases h : variation (K v o) B x=0
      · exact ⟨x,hx,Or.inr (no h)⟩
      · exact ⟨x,hx,Or.inl h⟩
    obtain ⟨a,w,mark,stop,_,_,inside,regular,off,axisFlux,lower,_,_,degenerate⟩ :=
      strongQS_circular_failure_degenerate_front ho he hq axis rp circle fail
    exact stop (extend a axisFlux w (inside mark) (regular w mark) off lower degenerate)

#print axioms strongQS_circular_invariance_iff_degenerate_front_extension
end QSR.Target
