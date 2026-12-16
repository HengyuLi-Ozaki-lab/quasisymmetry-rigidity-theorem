import QSR.VacuumObstruction
import QSR.Current
import QSR.LinearPropagation

noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.Current QSR.AxisHessian QSR.Rotation Matrix Set Filter
open scoped Topology ContDiff

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

/-- F1 and the definite normal Hessian force B to be tangent to every
point of the critical curve, using its given parametrization. -/
theorem flux_axis_tangency {Ω : Set V} {B : Field} {χ p : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hF : Flux Ω B p χ)
    (hγ : AxisParam γ) (hin : range γ ⊆ Ω) (hzero : ∀ s, grad χ (γ s) = 0)
    (hdef : ∀ s, NormalDefinite χ (γ s) (deriv γ s)) (t : ℝ) :
    ∃ k : ℝ, B (γ t) = k • deriv γ t := by
  have hx := hin (mem_range_self t)
  have hχ := (smoothAt_of_near hF.smoothFlux (subset_closure hx)).of_le two_le_smooth
  have hB := (smoothAt_of_near hE.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hfirst : (fun y => B y ⬝ᵥ grad χ y) =ᶠ[𝓝 (γ t)] fun _ => 0 := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hF.fieldTangent y hy
  exact kernel_parallel_tangent (hγ.2.1 t) (critical_tangent_kernel hγ hχ hzero) (hdef t)
    (field_in_hessian_kernel hχ hB (hzero t) hfirst)

/-- A prescribed constant multiple of the field, observed as the current at one
axis point, stays the same multiple on the entire axis. -/
theorem current_multiple_propagates {Ω : Set V} {B : Field} {p : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (hpar : ∀ t, ∃ k : ℝ, B (γ t) = k • deriv γ t)
    {s t k : ℝ} (hz : current B (γ s) = k • B (γ s)) : current B (γ t) = k • B (γ t) := by
  let c : ℝ → ℝ := fun y => (deriv γ y ⬝ᵥ B (γ y)) / (B (γ y) ⬝ᵥ B (γ y))
  have hmem (y : ℝ) := hin (mem_range_self y)
  have hn (y : ℝ) := hE.nonzero _ (subset_closure (hmem y))
  have hB (y : ℝ) := smoothAt_of_near hE.smoothB (subset_closure (hmem y))
  have hbc : Continuous (B ∘ γ) := continuous_iff_continuousAt.mpr fun y =>
    (hB y).continuousAt.comp hγ.1.continuous.continuousAt
  have hder : Continuous (fderiv ℝ B ∘ γ) := continuous_iff_continuousAt.mpr fun y =>
    (((hB y).of_le two_le_smooth).fderiv_right (m := 1) (by norm_num)).continuousAt.comp
      hγ.1.continuous.continuousAt
  have hc : Continuous c := by
    have hd := hγ.1.continuous_deriv (by simp)
    change Continuous fun y => (dotCLM (deriv γ y) ((B ∘ γ) y)) /
      (dotCLM ((B ∘ γ) y) ((B ∘ γ) y))
    exact (((dotCLM.continuous.comp hd).clm_apply hbc).div
      ((dotCLM.continuous.comp hbc).clm_apply hbc) (fun y => dotProduct_self_eq_zero.not.mpr (hn y)))
  have hv (y : ℝ) : deriv γ y = c y • B (γ y) := by
    obtain ⟨k, hk⟩ := hpar y
    have hk0 : k ≠ 0 := by
      intro h
      exact hn y (by simp [hk, h])
    have hdot : deriv γ y ⬝ᵥ deriv γ y ≠ 0 := dotProduct_self_eq_zero.not.mpr (hγ.2.1 y)
    have hck : c y * k = 1 := by
      simp only [c, hk, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp [hk0, hdot]
      ring
    rw [hk, smul_smul, hck, one_smul]
  let A : ℝ → V →L[ℝ] V := fun y => c y • fderiv ℝ B (γ y)
  let w := fun y => current B (γ y) - k • B (γ y)
  have ws : w s = 0 := sub_eq_zero.mpr hz
  apply sub_eq_zero.mp (QSR.LinearPropagation.zero_of_linear_ode A w (hc.smul hder) _ ws)
  intro y
  have curve := (hγ.1.differentiable (by simp) y).hasDerivAt
  have hj := (current_differentiableAt ((hB y).of_le two_le_smooth)).hasFDerivAt.comp_hasDerivAt y curve
  have hb := ((hB y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y curve
  rw [hv, map_smul, equilibrium_current_commutes hΩ hE (hmem y)] at hj
  rw [hv, map_smul] at hb
  have dw := hj.sub (hb.const_smul k)
  simpa [w, A, map_sub, map_smul, smul_sub, smul_comm k (c y)] using dw

/-- If the current vanishes once on a regular axis tangent to a nonzero
equilibrium field, it vanishes everywhere on that axis. Neither the
parametrization speed nor the current-to-field ratio is prescribed. -/
theorem current_zero_propagates {Ω : Set V} {B : Field} {p : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (hpar : ∀ t, ∃ k : ℝ, B (γ t) = k • deriv γ t)
    {s t : ℝ} (hz : current B (γ s) = 0) : current B (γ t) = 0 := by
  simpa using current_multiple_propagates hΩ hE hγ hin hpar (k := 0) (t := t) (by simpa using hz)

/-- For an arbitrary Killing strong-QS output, every interior critical
point of its flux has nonzero current. -/
theorem killing_current_at_every_axis_point {Ω : Set V} {B U : Field} {p χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p χ U) (hK : Killing Ω U)
    {x : V} (hx : x ∈ closure Ω) (hcritx : grad χ x = 0) : curl (fieldJet B x) ≠ 0 := by
  obtain ⟨γ, hγ, hin, hcrit, hdef⟩ := hQ.flux.axis
  obtain ⟨s, rfl⟩ := (hcrit x hx).mp hcritx
  obtain ⟨z, hz, hzcrit, hJ⟩ := killing_output_requires_current hΩ hE hQ hK
  obtain ⟨t, rfl⟩ := (hcrit z (subset_closure hz)).mp hzcrit
  have hzero (y : ℝ) : grad χ (γ y) = 0 :=
    (hcrit _ (subset_closure (hin (mem_range_self y)))).mpr (mem_range_self y)
  exact fun hs => hJ (current_zero_propagates hΩ hE hγ hin
    (flux_axis_tangency hΩ hE hQ.flux hγ hin hzero hdef) (t := t) hs)

#print axioms flux_axis_tangency
#print axioms current_multiple_propagates
#print axioms current_zero_propagates
#print axioms killing_current_at_every_axis_point

end QSR.Target
