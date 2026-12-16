import QSR.KillingJet
import QSR.RotationCurrent

noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.Rotation QSR.AxisHessian Set Filter Matrix
open scoped Topology ContDiff

/-- For a Killing output, the constant curl of its generator is perpendicular
to the tangent somewhere on the closed axis. There B is also tangent.
The Laplacian of the flux is nonzero by normal definiteness, so Q2 forces
nonzero current there. All hypotheses are those of the original proposition. -/
theorem killing_output_requires_current {Ω : Set V} {B U : Field} {p χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p χ U) (hK : Killing Ω U) :
    ∃ x ∈ Ω, grad χ x = 0 ∧ curl (fieldJet B x) ≠ 0 := by
  obtain ⟨γ, hγ, hin, hcrit, hnormal⟩ := hQ.flux.axis
  have mem_axis (t : ℝ) : γ t ∈ Ω := hin ⟨t, rfl⟩
  have hzero (t : ℝ) : grad χ (γ t) = 0 :=
    (hcrit _ (subset_closure (mem_axis t))).mpr ⟨t, rfl⟩
  let w := curl (fieldJet U (γ 0))
  obtain ⟨s, hrolle⟩ := axis_height_rolle hγ w
  let x := γ s
  have hx : x ∈ Ω := mem_axis s
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hχ := (smoothAt_of_near hQ.flux.smoothFlux (subset_closure hx)).of_le h2
  have hB := (smoothAt_of_near hE.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hU := (smoothAt_of_near hQ.smoothU (subset_closure hx)).differentiableAt (by simp)
  have ht := critical_tangent_kernel hγ hχ hzero
  have hF : (fun y => B y ⬝ᵥ grad χ y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hQ.flux.fieldTangent y hy
  have hker := field_in_hessian_kernel hχ hB (hzero s) hF
  obtain ⟨k, hk⟩ := kernel_parallel_tangent (hγ.2.1 s) ht (hnormal s) hker
  have orth : curl (fieldJet U x) ⬝ᵥ B x = 0 := by
    have hw : curl (fieldJet U x) = w := killing_curl_eq hΩ hQ.smoothU hK hx (mem_axis 0)
    rw [hw, hk, dotProduct_smul, hrolle, smul_zero]
  have hq2 : (fun y => B y ×₃ U y) =ᶠ[𝓝 x] grad χ := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hQ.crossEq y hy
  refine ⟨x, hx, hzero s, ?_⟩
  intro hJ
  apply normal_hessian_trace_ne (hγ.2.1 s) ht (hnormal s)
  simpa [hJ, orth] using flux_laplacian hB hU hq2

/-- A vacuum equilibrium with any legitimate strong QS input would be a
counterexample to the originally quantified ConjectureA. -/
theorem vacuum_input_refutes_ConjectureA {Ω : Set V} {B : Field} {p : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hinput : ∃ ψ U, StrongQS Ω B p ψ U)
    (hvac : ∀ x ∈ Ω, curl (fieldJet B x) = 0) : ¬ ConjectureA := by
  intro hA
  obtain ⟨χ, U, hQ, hK⟩ := hA Ω B p hΩ hE hinput
  obtain ⟨x, hx, _, hJ⟩ := killing_output_requires_current hΩ hE hQ hK
  exact hJ (hvac x hx)

#print axioms killing_output_requires_current
#print axioms vacuum_input_refutes_ConjectureA

end QSR.Target
