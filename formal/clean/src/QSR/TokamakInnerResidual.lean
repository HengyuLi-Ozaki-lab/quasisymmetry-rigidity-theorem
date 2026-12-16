import QSR.TokamakCutoffDecay
import QSR.TokamakCarlemanLimit

/-! Integrating inner-cutoff errors on shrinking physical balls. A fixed
Carleman weight with polynomial loss can be included in the residual. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open private physical_norm_bounds from QSR.TokamakCutoffDecay

/-- If a cutoff residual has fixed polynomial loss in the shrinking radius and
is bounded by derivatives up to order three of the true corrected field, its
whole-space Lebesgue L² norm goes to zero at each smooth circular axis point. -/
theorem strongQS_axis_inner_residual_limit {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    {x : V} (hx : x ∈ closure Ω) (critical : grad ψ x = 0)
    (G : ℝ → Scalar) (m : ℕ) (C : ℝ) (Cpos : 0 ≤ C)
    (errors : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ y : V, G ρ y ≠ 0 →
      cartLength (y-x) ≤ 2*ρ ∧ |G ρ y| ≤ C/ρ^m *
        ∑ j : Fin 4, ‖iteratedFDeriv ℝ j.val (corrected (K a o) B p) y‖) :
    Tendsto (fun ρ => eLpNorm (G ρ) 2 volume) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let U := corrected (K a o) B p
  obtain ⟨r,hr,_,flat⟩ := strongQS_circle_axis_cutoff_decay ho he hq an rp circle hx critical
    (m+1) 3 zero_lt_one
  let μ : Measure V := volume.restrict (ball x 1)
  let M := μ univ ^ (2:ℝ≥0∞).toReal⁻¹
  let D := C*4*2^(m+1)
  have finite : M ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    simp [μ]
  have small (d : ℝ) (hd : 0<d) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < d :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
  have bound : ∀ᶠ ρ : ℝ in 𝓝[>] 0, eLpNorm (G ρ) 2 volume ≤ M*ENNReal.ofReal (D*ρ) := by
    filter_upwards [self_mem_nhdsWithin,small (1/2) (by norm_num),small (r/2) (half_pos hr),errors]
      with ρ positive one near err
    have pρ : 0 < ρ := positive
    have loc (y : V) (h : G ρ y ≠ 0) : ‖y-x‖ ≤ 2*ρ :=
      (physical_norm_bounds _).1.trans (err y h).1
    have supp : Function.support (G ρ) ⊆ ball x 1 := by
      intro y hy
      rw [mem_ball,dist_eq_norm]
      exact (loc y hy).trans_lt (by linarith)
    rw [← eLpNorm_restrict_eq_of_support_subset supp]
    apply eLpNorm_le_of_ae_bound (μ := μ)
    apply Eventually.of_forall
    intro y
    by_cases z : G ρ y = 0
    · rw [z,norm_zero]
      dsimp [D]; positivity
    have py := loc y z
    have mem : y ∈ ball x r := by rw [mem_ball,dist_eq_norm]; exact py.trans_lt (by linarith)
    have terms (j : Fin 4) : ‖iteratedFDeriv ℝ j.val U y‖ ≤ (2*ρ)^(m+1) := by
      have f := (flat y mem j.val (by omega)).1
      have f₁ : ‖iteratedFDeriv ℝ j.val U y‖ ≤ ‖y-x‖^(m+1) := by simpa only [one_mul] using f
      exact f₁.trans (pow_le_pow_left₀ (norm_nonneg _) py _)
    have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun j _ => terms j)
    calc
      ‖G ρ y‖ = |G ρ y| := Real.norm_eq_abs _
      _ ≤ _ := (err y z).2
      _ ≤ C/ρ^m * (4*(2*ρ)^(m+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using sum
      _ = D*ρ := by
        dsimp [D]
        rw [mul_pow,pow_succ ρ]
        field_simp [pρ.ne']
        ring
  have ltend : Tendsto (fun ρ : ℝ => D*ρ) (𝓝[>] 0) (𝓝 0) := by
    have cont : Tendsto (fun y : ℝ => D*y) (𝓝 (0:ℝ)) (𝓝 (D*0)) :=
      (continuous_const.mul continuous_id : Continuous (fun y : ℝ => D*y)).continuousAt
    simpa using cont.mono_left nhdsWithin_le_nhds
  have cap : Tendsto (fun ρ : ℝ => M*ENNReal.ofReal (D*ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,mul_zero] using
      ENNReal.Tendsto.const_mul (a := M) (ENNReal.tendsto_ofReal ltend) (Or.inr finite)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
    (Eventually.of_forall fun _ => zero_le _) bound

#print axioms strongQS_axis_inner_residual_limit
end QSR.Target
