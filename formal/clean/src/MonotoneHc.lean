import FinalHd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MotionHc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Spectrum0x Time0s Time0t EndW0r FaceZ 
open Set Filter
open scoped Topology
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ p : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining} {c₀ θ : ℝ}

theorem periodic_stop {x z : ℝ → ℝ} {d : ℝ} (pd : 0<d)
    (px : Function.Periodic x d) (pz : Function.Periodic z d)
    (dx : Differentiable ℝ x) (dz : Differentiable ℝ z) (pos : ∀ s,0 < x s)
    (eq : ∀ s, x s*deriv z s-3*z s*deriv x s = -6*c₀*x s*(deriv x s)^2)
    (nc : c₀ ≠ 0) : x = fun _ => x 0 := by
  let g := fun s => -c₀*(z s/(x s)^3)
  have dg (s : ℝ) : HasDerivAt g (6*c₀^2*(deriv x s)^2/(x s)^3) s := by
    have nx := (pos s).ne'
    convert (((dz s).hasDerivAt.div (((dx s).hasDerivAt).pow 3) (pow_ne_zero _ nx)).const_mul (-c₀)) using 1
    norm_num
    rw [← mul_div_assoc,← neg_div,div_eq_div_iff (pow_ne_zero _ nx) (pow_ne_zero _ (pow_ne_zero _ nx))]
    linear_combination c₀ * (x s)^5 * eq s
  have mono : Monotone g := monotone_of_deriv_nonneg
    (fun s => (dg s).differentiableAt) (fun s => by
      rw [(dg s).deriv]
      have ps := pos s
      positivity)
  have pg : Function.Periodic g d := by
    intro s
    unfold g
    rw [px,pz]
  have cg := Ord.primitive_constant pg pd mono
  apply Ord.primitive_constant px pd
  apply monotone_of_deriv_nonneg dx
  intro s
  have e := (dg s).deriv
  rw [cg,deriv_const] at e
  have np : (x s)^3 ≠ 0 := pow_ne_zero _ (pos s).ne'
  have zz := (div_eq_zero_iff.mp e.symm).resolve_right np
  have zx := (mul_eq_zero.mp zz).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ nc))
  exact (sq_eq_zero_iff.mp zx).symm.le

end QSR.Integration.Ord.AxisField.Lower.MotionHc
