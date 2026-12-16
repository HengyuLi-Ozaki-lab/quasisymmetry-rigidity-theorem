import t1_smooth_tube

/-! Smooth unique continuation on a uniform tube about the entire round
magnetic axis of a Revision 4 input. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Set Matrix

/-- The same geometric rotation commutes with the input field at all points
within one positive Euclidean distance of its circular critical axis. -/
theorem strongQS_smooth_circular_axis_tube
    {Ω : Set V} {B u : Field} {p ψ : Scalar} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x∈closure Ω, grad ψ x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x)≤ε^2 → y∈Ω ∧ variation (K v o) B y=0 :=
  T1SmoothTube.strongQS_smooth_circular_axis_tube ho he hq vn rp circle

#print axioms strongQS_smooth_circular_axis_tube
end QSR.Target
