import QSR.TokamakInnerResidual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Euclidean radial cutoffs for the inner and outer annuli in Target T1. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet Set Metric Filter Matrix
open scoped ContDiff Topology
open private physical_norm_bounds from QSR.TokamakCutoffDecay

private def radialProfile (v : V) : ℝ :=
  Real.smoothTransition ((4 - v ⬝ᵥ v) / 3)

private theorem profile_smooth : ContDiff ℝ ∞ radialProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((dotCLM.contDiff.comp contDiff_id).clm_apply contDiff_id)).div_const 3)

private theorem radius_sq (v : V) : cartLength v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

private theorem profile_compact : HasCompactSupport radialProfile := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) 2)
  intro v hv
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  have large := h.trans_le (physical_norm_bounds v).1
  have out : radialProfile v = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [radius_sq v])
  exact hv out

/-- The value is one inside the physical radius ρ and zero beyond 2ρ. -/
def tokamakRadialCutoff (x : V) (ρ : ℝ) : Scalar :=
  fun y => radialProfile (ρ⁻¹ • (y-x))

theorem tokamak_radial_cutoff_values (x : V) {ρ : ℝ} (hr : 0 < ρ) :
    ContDiff ℝ ∞ (tokamakRadialCutoff x ρ) ∧ ∀ y : V,
      0 ≤ tokamakRadialCutoff x ρ y ∧ tokamakRadialCutoff x ρ y ≤ 1 ∧
      (cartLength (y-x) ≤ ρ → tokamakRadialCutoff x ρ y = 1) ∧
      (2*ρ ≤ cartLength (y-x) → tokamakRadialCutoff x ρ y = 0) := by
  refine ⟨profile_smooth.comp ((contDiff_id.sub contDiff_const).const_smul _), ?_⟩
  intro y
  refine ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _,?_,?_⟩
  · intro small
    apply Real.smoothTransition.one_of_one_le
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← radius_sq]
    have hlen := Real.sqrt_nonneg ((y-x) ⬝ᵥ (y-x))
    change 0 ≤ cartLength (y-x) at hlen
    have le := pow_le_pow_left₀ hlen small 2
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  · intro large
    apply Real.smoothTransition.zero_of_nonpos
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← radius_sq]
    have le := pow_le_pow_left₀ (by linarith : 0 ≤ 2*ρ) large 2
    field_simp
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith

/-- For each derivative order a single constant works for all centres and all
positive physical radii. The inner transition is one minus this cutoff. -/
theorem tokamak_radial_cutoff_derivatives (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x : V) (ρ : ℝ), 0 < ρ → ∀ y : V,
    ‖iteratedFDeriv ℝ j (tokamakRadialCutoff x ρ) y‖ ≤ C / ρ^j := by
  have order : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨C,bound⟩ := (profile_compact.iteratedFDeriv j).exists_bound_of_continuous
    (profile_smooth.continuous_iteratedFDeriv order)
  refine ⟨C,(norm_nonneg _).trans (bound 0),?_⟩
  intro x ρ hr y
  let L : V →L[ℝ] V := ρ⁻¹ • ContinuousLinearMap.id ℝ V
  change ‖iteratedFDeriv ℝ j (fun v => (radialProfile ∘ L) (v-x)) y‖ ≤ _
  rw [iteratedFDeriv_comp_sub,L.iteratedFDeriv_comp_right profile_smooth _ order]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have map_norm : ‖L‖ ≤ ρ⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(ρ⁻¹ : ℝ) • v‖ ≤ ρ⁻¹ * ‖v‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul (bound _) (pow_le_pow_left₀ (norm_nonneg _) map_norm _) (by positivity)
    ((norm_nonneg _).trans (bound 0))

/-- Each positive-order cutoff derivative is supported on the closed physical
transition annulus. The endpoints require no pointwise boundary convention. -/
theorem tokamak_radial_cutoff_derivative_annulus (x : V) {ρ : ℝ} (hr : 0 < ρ)
    (l : ℕ) (hl : l ≠ 0) (y : V) (active : iteratedFDeriv ℝ l (tokamakRadialCutoff x ρ) y ≠ 0) :
    ρ ≤ cartLength (y-x) ∧ cartLength (y-x) ≤ 2*ρ := by
  have rc : Continuous fun z : V => cartLength (z-x) :=
    (Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)).comp
      (continuous_id.sub continuous_const)
  have impossible (c : ℝ) (eqn : tokamakRadialCutoff x ρ =ᶠ[𝓝 y] fun _ => c) : False := by
    have within := eqn.filter_mono (nhdsWithin_le_nhds (s := (univ : Set V)))
    have same := within.iteratedFDerivWithin_eq (𝕜 := ℝ) eqn.self_of_nhds l
    simp only [iteratedFDerivWithin_univ,iteratedFDeriv_const_of_ne hl,Pi.zero_apply] at same
    exact active same
  constructor
  · by_contra! h
    apply impossible 1
    filter_upwards [rc.continuousAt.eventually_lt (continuousAt_const (y := ρ)) h] with z hz
    exact ((tokamak_radial_cutoff_values x hr).2 z).2.2.1 hz.le
  · by_contra! h
    apply impossible 0
    filter_upwards [(continuousAt_const (y := 2*ρ)).eventually_lt rc.continuousAt h] with z hz
    exact ((tokamak_radial_cutoff_values x hr).2 z).2.2.2 hz.le

open QSR.Rotation QSR.RotationVariation MeasureTheory
open scoped ENNReal

/-- An individual inner commutator term with the actual cutoff and corrected
field tends to zero in physical L². The signed coefficient may include a fixed
Carleman weight and is only bounded on the transition annulus. -/
theorem strongQS_axis_weighted_inner_cutoff_term {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    {x : V} (hx : x ∈ closure Ω) (critical : grad ψ x = 0)
    {l : ℕ} (hl : l ≠ 0) (j : Fin 4) (k : Fin 3) (v : Fin l → V) (w : Fin j.val → V)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (A : ℝ → Scalar) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (weight : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ y, ρ ≤ cartLength (y-x) → cartLength (y-x) ≤ 2*ρ →
      |A ρ y| ≤ C / ρ^m) :
    Tendsto (fun ρ => eLpNorm (fun y => A ρ y *
        iteratedFDeriv ℝ l (tokamakRadialCutoff x ρ) y v *
        (iteratedFDeriv ℝ j.val (corrected (K a o) B p) y w) k) 2 volume) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let U := corrected (K a o) B p
  obtain ⟨D,hD,db⟩ := tokamak_radial_cutoff_derivatives l
  apply strongQS_axis_inner_residual_limit ho he hq an rp circle hx critical _ (m+l) (C*D) (mul_nonneg hC hD)
  filter_upwards [self_mem_nhdsWithin,weight] with ρ pos wt
  have hr : 0 < ρ := pos
  intro y hn
  have nz : iteratedFDeriv ℝ l (tokamakRadialCutoff x ρ) y ≠ 0 := by
    intro hz
    exact hn (by simp [hz])
  obtain ⟨inner,outer⟩ := tokamak_radial_cutoff_derivative_annulus x hr l hl y nz
  refine ⟨outer,?_⟩
  let J := iteratedFDeriv ℝ l (tokamakRadialCutoff x ρ) y
  let H := iteratedFDeriv ℝ j.val U y
  have cut : |J v| ≤ D / ρ^l := by
    have b : ‖J v‖ ≤ ‖J‖ := by simpa using J.le_opNorm_mul_prod_of_le hv
    exact b.trans (db x ρ hr y)
  have fld : |(H w) k| ≤ ∑ n : Fin 4, ‖iteratedFDeriv ℝ n.val U y‖ := by
    have b : ‖H w‖ ≤ ‖H‖ := by simpa using H.le_opNorm_mul_prod_of_le hw
    exact ((norm_le_pi_norm (H w) k).trans b).trans
      (Finset.single_le_sum (f := fun n : Fin 4 => ‖iteratedFDeriv ℝ n.val U y‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  change |A ρ y * J v * (H w) k| ≤ _
  rw [abs_mul,abs_mul]
  have product := mul_le_mul (wt y inner outer) cut (abs_nonneg _) (div_nonneg hC (pow_nonneg hr.le _))
  rw [div_mul_div_comm,← pow_add] at product
  exact mul_le_mul product fld (abs_nonneg _) (div_nonneg (mul_nonneg hC hD) (pow_nonneg hr.le _))

#print axioms tokamak_radial_cutoff_derivative_annulus
#print axioms strongQS_axis_weighted_inner_cutoff_term

#print axioms tokamak_radial_cutoff_values
#print axioms tokamak_radial_cutoff_derivatives
end QSR.Target
