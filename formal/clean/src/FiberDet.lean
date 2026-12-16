import Fiber18

/-! Exact principal determinant, Jacobian and angular identity. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

namespace Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k h : F}
variable (f : Fiber d k h)

theorem jacobian [CharZero F] :
    2*f.x*ii F - 2*f.y*1 = 2*ii F*f.z ∧ 2*ii F*f.z ≠ 0 := by
  refine ⟨?_,mul_ne_zero (mul_ne_zero two_ne_zero ?_) f.z_ne⟩
  · unfold z
    linear_combination -2*f.y * ii_square F
  · exact (map_ne_zero _).mpr Complex.I_ne_zero

theorem angular :
    2*ii F*(f.x*d f.y - f.y*d f.x) = 2*f.m*f.N - f.s := by
  have dm : f.m*f.N = d f.z * (f.x - ii F*f.y) := by
    rw [m,f.factor,← mul_assoc,div_mul_cancel₀ _ f.z_ne]
  have c : d (ii F) = 0 := d.map_algebraMap _
  rw [mul_assoc 2 f.m,dm]
  simp only [s,N,z,pow_two,Derivation.map_add,Derivation.leibniz,smul_eq_mul,c]
  linear_combination 2 * d f.y * f.y * ii_square F

end Fiber

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def deltaSection (h : Ready u m) : R := lift (Pivot.Δ m) (by
  intro s
  rw [show Pivot.Δ m = fun t =>
      16*Pivot.k m t*((Pivot.g₁ m t)^2+(Pivot.g₂ m t)^2)/m.a from funext (Pivot.determinant h)]
  exact ((analyticAt_const.mul (h.analytic s).2.1).mul
    (((Pivot.analytic_g h s).1.pow 2).add ((Pivot.analytic_g h s).2.pow 2))).div
      analyticAt_const m.a_ne)

theorem fiber_det (h : Ready u m) (f : Fiber δ (inc (curvature h)) (inc (shear h)))
    {p q : R} (ep : f.p = inc p) (eq : f.q = inc q)
    (hp : ∀ s, p.val s = (Pivot.P m s : ℂ)) (hq : ∀ s, q.val s = (Pivot.Q m s : ℂ)) :
    inc (curvature h)^3 * inc (deltaSection h) = algebraMap ℂ K m.a * f.N := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have t : 4*curvature h^3*deltaSection h =
      algebraMap ℂ R m.a * ((curvature h^3*p)^2+(2*q)^2) := by
    apply Subtype.ext
    funext s
    have e : 4*Pivot.k m s^3*Pivot.Δ m s =
        m.a * ((Pivot.k m s^3*Pivot.P m s)^2+(2*Pivot.Q m s)^2) := by
      unfold Pivot.Δ Pivot.C Pivot.H
      field_simp [(Pivot.positive h s).ne']
      ring
    have a := congrArg Complex.ofReal e
    push_cast at a
    rw [← hp s,← hq s] at a
    exact a
  have a := congrArg inc t
  simp only [map_mul,map_add,map_pow,map_ofNat,inc.commutes] at a
  rw [Fiber.N,Fiber.x,Fiber.y,ep,eq]
  linear_combination a/4

end QSR.Integration.Ord.AxisField
