import Ordinary14

/-! One-sided rotational traces and the rotation pairing on a regular
interior flux level. Neither tangency nor a nonvanishing generator on
the level is a new assumption. -/
noncomputable section
namespace QSR.DC
open QSR.Target QSR.LocalJet QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TransverseFlux QSR.TokamakMeridionalObstruction Matrix Filter Set
open scoped ContDiff Topology
open private pairing_cov from QSR.Release2.a3.inner_band
open private derivative_on_level from QSR.RegularFluxRotation

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V} {α : ℝ}
  (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
  (side : LowerSide Ω B ψ a o α w)
include ho he hq side

theorem front_jets (x : V) (hx : x ∈ level Ω ψ w) (n : ℕ) :
    iteratedFDeriv ℝ n (QSR.RotationVariation.variation (K a o) B) x = 0 ∧
    iteratedFDeriv ℝ n (act (K a o) ψ) x = 0 := by
  have inside := (tokamak_regular_level_geometry ho hq.flux side.inside side.regular).2.1
  exact tokamak_flux_defect_jets_on_level (a:=a) (o:=o) ho he hq side.away side.axisValue
    (fun y hy lt => show y ∈ symmetrySet B ψ a o from
      mem_of_mem_nhds (side.lower y (subset_closure hy) lt)) x (inside hx) (by rw [hx.2]) n

theorem front_trace (x : V) (hx : x ∈ level Ω ψ w) :
    QSR.RotationVariation.variation (K a o) B x = 0 ∧ act (K a o) ψ x = 0 ∧ fderiv ℝ (act (K a o) ψ) x = 0 := by
  obtain ⟨v,g⟩ := front_jets ho he hq side x hx 0
  have d := (front_jets ho he hq side x hx 1).2
  refine ⟨norm_eq_zero.mp ?_, norm_eq_zero.mp ?_, norm_eq_zero.mp ?_⟩
  · simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm v
  · simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm g
  · simpa only [←norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero,norm_zero]
      using congrArg norm d

theorem front_rotation_ne (an : a ≠ 0) (x : V) (hx : x ∈ level Ω ψ w) :
    K a o x ≠ 0 := by
  obtain ⟨_,ins,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  obtain ⟨comm,_,zero⟩ := front_trace ho he hq side x hx
  intro bad
  have nz := (fixed_rotation_flux_drift he hq.flux (ins hx) an (reg x hx) bad
    (sub_eq_zero.mp comm)).2
  rw [zero] at nz
  exact nz rfl

theorem front_rotation_band (an : a ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure Ω, |ψ x - ψ w| < ε → ε ≤ ‖K a o x‖ := by
  obtain ⟨_,ins,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  apply regular_flux_rotation_band ho he hq.flux an
  · intro x hx eq
    exact hx.2 (ho.isOpen.interior_eq.symm ▸ ins ⟨hx.1,eq⟩)
  · exact fun y hy h => reg y ⟨subset_closure hy,h⟩
  · exact fun y hy h => (front_trace ho he hq side y ⟨subset_closure hy,h⟩).2.1
  · exact fun y hy h => sub_eq_zero.mp (front_trace ho he hq side y ⟨subset_closure hy,h⟩).1

theorem front_pairing : constant Ω ψ (pairing B (K a o)) w := by
  obtain ⟨_,ins,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  obtain ⟨P,pf⟩ := hq.flux.pressureProfile
  have pair := strongQS_regular_level_pairing ho he hq side.inside side.regular
  have whole := @strongQS_scalar_constant_on_regular_level Ω B u p ψ (pairing B (K a o))
    ho he hq w side.inside side.regular
  apply fun y hy => whole ?_ ?_ y hy.1 hy.2
  · intro y hy
    have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
    exact (dotCLM.differentiableAt.comp y
      ((smoothAt_of_near he.smoothB hy.1).differentiableAt (by simp))).clm_apply
      (sk.differentiable (by simp) y)
  · intro y hy
    obtain ⟨comm,kt,_⟩ := front_trace ho he hq side y hy
    have g := (pairing_cov he hy.1 comm).1
    have dψ : fderiv ℝ ψ y ≠ 0 := by
      intro e
      exact reg y hy (funext fun i => by simp [grad,e])
    have dC := (dotCLM.differentiableAt.comp y
      ((smoothAt_of_near hq.smoothU hy.1).differentiableAt (by simp))).clm_apply
      ((smoothAt_of_near he.smoothB hy.1).differentiableAt (by simp))
    have dKC := derivative_on_level (f:=fun v => u v ⬝ᵥ B v - B w ⬝ᵥ u w)
      ((smoothAt_of_near hq.flux.smoothFlux hy.1).hasStrictFDerivAt (by simp))
      dψ (dC.sub_const _) (by
        filter_upwards [ho.isOpen.mem_nhds (ins hy)] with v iv eq
        exact sub_eq_zero.mpr ((dotProduct_comm ..).trans
          (pair v (subset_closure iv) (eq.trans hy.2)))) kt
    rw [fderiv_sub_const] at dKC
    have kp : fderiv ℝ p y (K a o y)=0 := by
      rw [(regular_pressure_profile ho he hq.flux (ins hy) pf dψ).2,ContinuousLinearMap.smul_apply]
      change _ * act (K a o) ψ y = 0
      rw [kt,mul_zero]
    have cross (v j k : V) : v ⬝ᵥ -(j ×₃ k) = k ⬝ᵥ (j ×₃ v) := by
      simp [cross_apply,dotProduct,Fin.sum_univ_three]; ring
    constructor
    · rw [←eval_grad,g,cross,he.force y (ins hy),eval_grad,kp]
    · rw [←eval_grad,g,cross,eq_neg_of_add_eq_zero_left (hq.covectorEq y (ins hy)),
        dotProduct_neg,eval_grad,dKC,neg_zero]

end QSR.DC
