import QSR.Release2.mb.regular_surface

/-! M-c: the two-sided germ on the entire offending level contradicts the
stopping-point property. Boundary points are included in the conclusion. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Set Filter Matrix
open scoped Topology

theorem strongQS_circular_N_closed_invariance {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (axis : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) :
    ∀ y∈closure Ω, variation (K v o) B y=0 ∧ act (K v o) ψ y=0 := by
  classical
  by_contra! fails
  obtain ⟨x,hx,no⟩ := fails
  have fail : ∃ x∈closure Ω, variation (K v o) B x≠0 ∨ act (K v o) ψ x≠0 := by
    by_cases w : variation (K v o) B x=0
    · exact ⟨x,hx,Or.inr (no w)⟩
    · exact ⟨x,hx,Or.inl w⟩
  obtain ⟨α,w,z,hw,hz,_,_,inside,reg,pos,lower,stop,_,_,product⟩ :=
    strongQS_first_front_mixed_points_of_N ho he hq axis rp circle condition fail
  have both := strongQS_regular_front_whole_surface ho he hq v o (α:=α) (inside hz) (reg z hz)
    (hz.2.symm ▸ pos) (fun y hy lt => lower _ hy (by simpa only [hz.2] using lt)) product
  exact stop (both w hw.1 hz.2.symm)

#print axioms strongQS_circular_N_closed_invariance
end QSR.Target
