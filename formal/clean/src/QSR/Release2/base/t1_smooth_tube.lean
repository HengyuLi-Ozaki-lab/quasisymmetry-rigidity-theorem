import QSR.Release2.base.t1_physical_factors_to_tube
import QSR.Release2.base.t1_high_hessian
import QSR.Release2.base.t1_shifted_model_estimate

/-! Unconditional smooth circular-axis tube. The output is the vanishing of
the physical rotation defect on one Euclidean tube about the full critical set. -/
noncomputable section
namespace T1SmoothTube
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.RotationVariation QSR.Rotation
open T1PhysicalFactorsToTube Set Matrix
open scoped Topology ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private theorem actual_shifted_family : ShiftedFlatFamily 9600000 := by
  intro o a ap
  have rp : 0<1/(8*a) := by positivity
  refine ⟨1/(8*a),rp,3,?_⟩
  intro n num
  have nreal : (3:ℝ)≤n := by exact_mod_cast num
  have cap : (a*((n:ℝ)+1/4))*(1/(8*a)) ≤ n/4 := by
    rw [show (a*((n:ℝ)+1/4))*(1/(8*a))=((n:ℝ)+1/4)/8 by field_simp; ring]
    linarith
  exact T1ShiftedModelEstimate.shifted_flat_estimates num (by positivity) rp cap (by linarith) (by linarith) o

/-- Revision 4 equilibrium and strong QS on a round magnetic axis imply that
the geometric rotation commutes with B throughout a uniform closed-radius tube.
No analyticity or auxiliary Carleman estimates are assumed. -/
theorem strongQS_smooth_circular_axis_tube
    {Ω : Set V} {B u : Field} {p ψ : Scalar} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x∈closure Ω, grad ψ x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x)≤ε^2 → y∈Ω ∧ variation (K v o) B y=0 := by
  apply tube_of_two_families (CH := 7800) (by norm_num) (by norm_num) _ actual_shifted_family ho he hq vn rp circle
  intro B' p' α' o' n a R M H₀ num ap cap start matrix
  exact T1HighHessian.high_sector_of_physical_ball num ap cap start matrix

#print axioms strongQS_smooth_circular_axis_tube
end T1SmoothTube
