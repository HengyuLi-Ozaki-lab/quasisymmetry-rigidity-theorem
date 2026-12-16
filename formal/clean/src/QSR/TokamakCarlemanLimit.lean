import QSR.TokamakSmoothTube
import QSR.AxisClosureMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Removing a fixed outer cutoff after an actual Carleman estimate. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Filter Set Matrix MeasureTheory
open scoped Topology ContDiff ENNReal

/-- Euclidean physical ball. The ambient volume on the Cartesian product is
Lebesgue measure in its three coordinates. -/
def tokamakEuclideanBall (x : V) (r : ℝ) : Set V := {y | cartLength (y-x) < r}

private theorem length_cont : Continuous cartLength :=
  Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)

private theorem open_ball (x : V) (r : ℝ) : IsOpen (tokamakEuclideanBall x r) :=
  isOpen_lt (length_cont.comp (continuous_id.sub continuous_const)) continuous_const

/-- The actual local L² norm of the Euclidean length, with infinity retained. -/
def tokamakBallL2 (U : Field) (x : V) (r : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun y => cartLength (U y)) 2 (volume.restrict (tokamakEuclideanBall x r))

/-- The norm is forced to zero by a quantitative estimate on an unbounded set
of real parameters. The radii and the constants are fixed before taking τ large. -/
theorem tokamak_carleman_outer_scalar_limit {E : ℝ≥0∞} {r₁ r₂ c C : ℝ}
    (h₁ : 0 < r₁) (gap : r₁ < r₂) (hc : 0 < c)
    (estimate : ∀ M : ℝ, ∃ τ ≥ M, E ≤ ENNReal.ofReal (C * τ ^ (-(2:ℝ)) * (r₁/r₂) ^ (c*τ))) : E = 0 := by
  have h₂ := h₁.trans gap
  have hRatio := tendsto_rpow_atTop_of_base_lt_one (r₁/r₂)
    (by linarith [div_pos h₁ h₂]) ((div_lt_one h₂).mpr gap)
  have gapDecay : Tendsto (fun τ : ℝ => (r₁/r₂)^(c*τ)) atTop (𝓝 0) :=
    hRatio.comp (tendsto_id.const_mul_atTop hc)
  have tail : Tendsto (fun τ : ℝ => C * τ ^ (-(2:ℝ)) * (r₁/r₂) ^ (c*τ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < (2:ℝ) by norm_num)).const_mul C).mul gapDecay
  have en : Tendsto (fun τ : ℝ => ENNReal.ofReal (C * τ ^ (-(2:ℝ)) * (r₁/r₂)^(c*τ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp tail
  exact le_antisymm (ge_of_tendsto_of_frequently en (frequently_atTop.mpr estimate)) bot_le

/-- Cancel the positive inner weight from the actual weighted inequality. The
lower bound for its logarithmic gap gives the explicit ratio of physical radii. -/
theorem tokamak_carleman_weight_gap_bound {E : ℝ≥0∞} {r₁ r₂ c C τ Hin Hout : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hτ : 0 < τ) (hC : 0 ≤ C)
    (gap : c*τ*Real.log (r₂/r₁) ≤ Hin-Hout)
    (weighted : ENNReal.ofReal (τ^2 * Real.exp Hin) * E ≤ ENNReal.ofReal (C * Real.exp Hout)) :
    E ≤ ENNReal.ofReal (C * τ ^ (-(2:ℝ)) * (r₁/r₂)^(c*τ)) := by
  have positive : 0 < τ^2 * Real.exp Hin := by positivity
  have divide : E ≤ ENNReal.ofReal ((C * Real.exp Hout)/(τ^2 * Real.exp Hin)) := by
    rw [ENNReal.ofReal_div_of_pos positive,ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr positive).ne') (Or.inl ENNReal.ofReal_ne_top)]
    simpa only [mul_comm E (ENNReal.ofReal (τ^2 * Real.exp Hin))] using weighted
  have ratio : Real.exp Hout / Real.exp Hin ≤ (r₁/r₂)^(c*τ) := by
    rw [← Real.exp_sub,Real.rpow_def_of_pos (div_pos h₁ h₂),Real.exp_le_exp,Real.log_div h₁.ne' h₂.ne']
    rw [Real.log_div h₂.ne' h₁.ne'] at gap
    linarith
  apply divide.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.rpow_neg hτ.le,Real.rpow_two]
  calc
    _ = (C*(τ^2)⁻¹)*(Real.exp Hout / Real.exp Hin) := by simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ratio (by positivity)

/-- The extended L² estimate for a continuous Euclidean field yields pointwise
vanishing on the entire smaller open ball, including its centre. -/
theorem tokamak_zero_on_ball_of_carleman_bound {U : Field} {x : V} {r₁ r₂ c C : ℝ}
    (h₁ : 0 < r₁) (gap : r₁ < r₂) (hc : 0 < c) (cont : ContinuousOn U (tokamakEuclideanBall x r₁))
    (estimate : ∀ M : ℝ, ∃ τ ≥ M, tokamakBallL2 U x r₁ ≤
      ENNReal.ofReal (C * τ ^ (-(2:ℝ)) * (r₁/r₂)^(c*τ))) : EqOn U 0 (tokamakEuclideanBall x r₁) := by
  let D := tokamakEuclideanBall x r₁
  have op : IsOpen D := open_ball _ _
  have cf : ContinuousOn (fun y => cartLength (U y)) D := length_cont.comp_continuousOn cont
  have ev : (fun y => cartLength (U y)) =ᵐ[volume.restrict D] (0 : Scalar) :=
    (eLpNorm_eq_zero_iff (cf.aestronglyMeasurable op.measurableSet) (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp
      (tokamak_carleman_outer_scalar_limit h₁ gap hc estimate)
  have points := Measure.eqOn_open_of_ae_eq (μ := volume) ev op cf continuousOn_const
  intro y hy
  have van : cartLength (U y) = 0 := points hy
  have nn : 0 ≤ U y ⬝ᵥ U y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact dotProduct_self_eq_zero.mp ((Real.sqrt_eq_zero nn).mp van)

/-- The remaining analytic estimate is explicitly quantified at each axis mark.
Once available for the true corrected field on an interior Euclidean ball, it
implies commutation on a single closed tube around the entire magnetic axis. -/
theorem strongQS_tube_of_carleman_outer_bounds {Ω : Set V} {B u : Field} {p ψ : Scalar} {a o : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (outer : ∀ x ∈ closure Ω, grad ψ x = 0 → ∃ r₁ r₂ c C : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ 0 < c ∧
      tokamakEuclideanBall x r₁ ⊆ Ω ∧ ∀ M : ℝ, ∃ τ ≥ M, tokamakBallL2 (corrected (K a o) B p) x r₁ ≤
        ENNReal.ofReal (C * τ ^ (-(2:ℝ)) * (r₁/r₂)^(c*τ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y ∈ Ω ∧ variation (K a o) B y = 0 := by
  apply strongQS_tube_of_corrected_zero_germs ho he hq
  intro x hx crit
  obtain ⟨r₁,r₂,c,C,hr,gap,hc,inside,est⟩ := outer x hx crit
  let X := K a o
  have continuousU : ContinuousOn (corrected X B p) (tokamakEuclideanBall x r₁) := by
    intro y hy
    have mem := subset_closure (inside hy)
    have sb := smoothAt_of_near he.smoothB mem
    have sp := smoothAt_of_near he.smoothP mem
    have sx : ContDiffAt ℝ ∞ X y := (crossCLM a).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
    have sw : ContDiffAt ℝ ∞ (variation X B) y := ((sb.fderiv_right (m := ∞) (by simp)).clm_apply sx).sub
      ((sx.fderiv_right (m := ∞) (by simp)).clm_apply sb)
    have sh : ContDiffAt ℝ ∞ (strength B) y := (dotCLM.contDiff.contDiffAt.comp y sb).clm_apply sb
    have sy : ContDiffAt ℝ ∞ (act X p) y := (sp.fderiv_right (m := ∞) (by simp)).clm_apply sx
    have hn : strength B y ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero y mem)
    exact (sw.add ((sy.div sh hn).smul sb)).continuousAt.continuousWithinAt
  have zero := tokamak_zero_on_ball_of_carleman_bound hr gap hc continuousU est
  apply zero.eventuallyEq_of_mem ((open_ball x r₁).mem_nhds _)
  change cartLength (x-x) < r₁
  simpa [cartLength] using hr

/-- Version before cancellation of the evaluated inner and outer weights. The
two weights may depend on each admissible parameter, while radii and constants
are chosen only once at each original critical point. -/
theorem strongQS_tube_of_weighted_carleman_bounds {Ω : Set V} {B u : Field} {p ψ : Scalar} {a o : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (outer : ∀ x ∈ closure Ω, grad ψ x = 0 → ∃ r₁ r₂ c C : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ 0 < c ∧ 0 ≤ C ∧
      tokamakEuclideanBall x r₁ ⊆ Ω ∧ ∀ M : ℝ, ∃ τ ≥ M, ∃ Hin Hout : ℝ,
        c*τ*Real.log (r₂/r₁) ≤ Hin-Hout ∧
        ENNReal.ofReal (τ^2 * Real.exp Hin) * tokamakBallL2 (corrected (K a o) B p) x r₁ ≤
          ENNReal.ofReal (C * Real.exp Hout)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y ∈ Ω ∧ variation (K a o) B y = 0 := by
  apply strongQS_tube_of_carleman_outer_bounds ho he hq
  intro x hx crit
  obtain ⟨r₁,r₂,c,C,hr,gap,hc,hC,inside,est⟩ := outer x hx crit
  refine ⟨r₁,r₂,c,C,hr,gap,hc,inside,?_⟩
  intro M
  obtain ⟨τ,ht,Hin,Hout,g,weighted⟩ := est (max 1 M)
  exact ⟨τ,(le_max_right _ _).trans ht,tokamak_carleman_weight_gap_bound hr (hr.trans gap)
    ((zero_lt_one.trans_le (le_max_left _ _)).trans_le ht) hC g weighted⟩

#print axioms tokamak_carleman_outer_scalar_limit
#print axioms tokamak_carleman_weight_gap_bound
#print axioms tokamak_zero_on_ball_of_carleman_bound
#print axioms strongQS_tube_of_carleman_outer_bounds
#print axioms strongQS_tube_of_weighted_carleman_bounds
end QSR.Target
