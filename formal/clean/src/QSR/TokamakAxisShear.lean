import QSR.AxisScalarReturn

/-! The first-order section of an original equilibrium with a circular critical axis. -/

noncomputable section

namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set
open scoped ContDiff

private theorem shear_differentiable {B : Field} {x : V}
    (hb : ContDiffAt ℝ ∞ B x) (hp : 0 < strength B x) (dn : delta B x ≠ 0)
    (gp : grad (strength B) x ≠ 0) : DifferentiableAt ℝ (magneticAxisShear B) x := by
  have data := data_smooth hb
  have gradDiff {f : Scalar} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (grad f) x :=
    coordGradient.differentiableAt.comp x
      ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have gs := gradDiff data.1
  have js := gradDiff data.2.1
  have h := data.1.differentiableAt (by simp)
  have lg := ((dotCLM.differentiableAt.comp x gs).clm_apply gs).hasFDerivAt.sqrt
    (dotProduct_self_eq_zero.not.mpr gp)
  have lb := h.hasFDerivAt.sqrt hp.ne'
  let κ := fun y => cartLength (grad (strength B) y) / (2 * strength B y)
  have den : (2:ℝ) * strength B x ≠ 0 := mul_ne_zero (by norm_num) hp.ne'
  have divDiff {f g : Scalar} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
      (hn : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
    simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)
  have kd : DifferentiableAt ℝ κ x := divDiff lg.differentiableAt (h.const_mul 2) den
  have kn : κ x ≠ 0 := div_ne_zero (ne_of_gt (Real.sqrt_pos.2
    (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (grad (strength B) x i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr gp))))) den
  exact divDiff (lb.differentiableAt.mul ((dotCLM.differentiableAt.comp x gs).clm_apply js)).neg
    ((kd.pow 2).mul (data.2.2.2.2.differentiableAt (by simp))) (mul_ne_zero (pow_ne_zero 2 kn) dn)

/-- Under the original hypotheses and Euclidean roundness alone, the normalized
Frenet curvature and the magnetic shear have a single value on the entire critical
axis. The magnetic derivative of the shear vanishes there, in Cartesian fields. -/
theorem strongQS_circle_axis_uniform_curvature_shear {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (circle : ∃ a c : V, ∃ r : ℝ, a ≠ 0 ∧ 0 < r ∧ ∀ y : V,
      (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r) :
    ∃ k s : ℝ, 0 < k ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      cartLength (grad (strength B) x) / (2 * strength B x) = k ∧
      magneticAxisShear B x = s ∧ fderiv ℝ (magneticAxisShear B) x (B x) = 0 := by
  have jerk := (strongQS_axis_circle_iff_jerk_zero ho he hq).mp circle
  have obs x hx hz := (strongQS_axis_jerk_zero_iff ho he hq hx hz).mp (jerk x hx hz)
  obtain ⟨n, hn⟩ := strongQS_axis_acceleration_autonomous_const ho he hq
    (f := fun _ => 0) continuous_const (fun x hx hz => (obs x hx hz).1)
  obtain ⟨h,D,η,lam,hp,dn,_,ric⟩ := strongQS_axis_shear_riccati ho he hq
  obtain ⟨γ,curve,hin,crit,definite⟩ := hq.flux.axis
  have mem t := subset_closure (hin (mem_range_self t))
  have zero t := (crit _ (mem t)).mpr (mem_range_self t)
  let k := Real.sqrt (4*n) / (2*h)
  have curvature (x : V) (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
      cartLength (grad (strength B) x) / (2 * strength B x) = k := by
    have axmem := hin ((crit x hx).mp hz)
    have ag := axis_acceleration ho he hq.flux axmem hz
    have gval : grad (strength B) x = (2:ℝ) • (material B B x) := by
      change _ = (2:ℝ) • fderiv ℝ B x (B x)
      rw [ag,smul_smul]; norm_num
    have a := hn x hx hz
    change material B B x ⬝ᵥ material B B x = n at a
    rw [cartLength, gval, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      a, (ric x hx hz).1]
    dsimp [k]
    ring_nf
  have kp : 0 < k := (curvature _ (mem 0) (zero 0)) ▸
    (strongQS_axis_shear_from_field ho he hq (mem 0) (zero 0)).1
  have df (x : V) (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
      DifferentiableAt ℝ (magneticAxisShear B) x := by
    have data := ric x hx hz
    apply shear_differentiable (smoothAt_of_near he.smoothB hx) (data.1 ▸ hp) (data.2.1 ▸ dn)
    intro bad
    have cv := curvature x hx hz
    simp [bad,cartLength] at cv
    exact kp.ne' cv.symm
  let a := -D/(4*h^3)
  let b := 4*h^2*η/D
  let rate := fun s : ℝ => Real.sqrt h * ((lam - a/k^2)/k^2 - b - a*s^2)
  have law (x : V) (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
      fderiv ℝ (magneticAxisShear B) x (B x) = rate (magneticAxisShear B x) := by
    obtain ⟨strength_eq, _, _, _, eqn⟩ := ric x hx hz
    have cv := curvature x hx hz
    rw [strength_eq] at cv
    have tor := (obs x hx hz).2
    unfold magneticAxisTorsion at tor
    rw [strength_eq] at tor
    have bl : cartLength (B x) = Real.sqrt h := congrArg Real.sqrt strength_eq
    change 2 * _ = lam - a / _^2 - _^2 * (b+a*(magneticAxisShear B x)^2+
      fderiv ℝ (magneticAxisShear B) x (B x)/cartLength (B x)) at eqn
    rw [tor, cv, bl, mul_zero] at eqn
    dsimp only [rate]
    field_simp [kp.ne', (Real.sqrt_pos.2 hp).ne'] at eqn ⊢
    linarith only [eqn]
  have cr : Continuous rate := by dsimp [rate]; fun_prop
  have van := strongQS_axis_autonomous_scalar_rate ho he hq cr df law
  have uniform := (axis_field_trace_const_iff curve
    (flux_axis_tangency ho he hq.flux curve hin zero definite)
    (fun t => he.nonzero _ (mem t)) (fun t => df _ (mem t) (zero t))).mpr
    (fun t => van _ (mem t) (zero t))
  refine ⟨k,magneticAxisShear B (γ 0),kp,?_⟩
  intro x hx hz
  obtain ⟨t,rfl⟩ := (crit x hx).mp hz
  exact ⟨curvature _ hx hz, uniform t, van _ hx hz⟩

#print axioms strongQS_circle_axis_uniform_curvature_shear

end QSR.Target
