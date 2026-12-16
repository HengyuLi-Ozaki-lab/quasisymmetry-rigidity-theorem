import FinalAC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace ConstAE
open FaceZ





theorem noIntercept {c h : ℝ} (pc : 0<c) {i z a : ℂ} (nz : z≠0)
    (R1 : 2*(z+4)*i-(h:ℂ)*z=0)
    (H0 : -(z-8)*a*(c:ℂ)+9*z*i^2+2*(c:ℂ)*(z-2)=0)
    (H1 : (2-13*z+18*z*a)*i=0)
    (H2 : (10-14*z)*a+9*z*a^2+6*(z-1)=0) : i=0 := by
  by_contra ni
  have f := (mul_eq_zero.mp H1).resolve_right ni
  have q : 7*z^2+16*z-12=0 := by
    linear_combination 12*z*H2-(6*a*z-5*z+6)*f
  have r : 2916*i^2+(133*z+550)*(c:ℂ)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    linear_combination 324*z*H0+18*(z-8)*(c:ℂ)*f-(-19*(c:ℂ)*z+24*(c:ℂ))*q
  have v : z^2*(h:ℂ)^2*729+(z+4)^2*(133*z+550)*(c:ℂ)=0 := by
    linear_combination (z+4)^2*r-729*((h:ℂ)*z+2*(z+4)*i)*R1
  let U : ℂ := 26332*(c:ℂ)-11664*(h:ℂ)^2
  let V : ℂ := 77320*(c:ℂ)+8748*(h:ℂ)^2
  have m : U*z+V=0 := by
    unfold U V
    linear_combination 7*v-(133*(c:ℂ)*z+1310*(c:ℂ)+729*(h:ℂ)^2)*q
  have e : 7*V^2-16*U*V-12*U^2=0 := by
    linear_combination U^2*q-(7*U*z-7*V+16*U)*m
  have eq : 11664*(c:ℂ)^2+337852*(c:ℂ)*(h:ℂ)^2+6561*(h:ℂ)^4=0 := by
    unfold U V at e
    linear_combination e/81648
  have bad : 11664*c^2+337852*c*h^2+6561*h^4=0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_zero] using eq
  exact (show 0<11664*c^2+337852*c*h^2+6561*h^4 by positivity).ne' bad

def Choices (z a : ℂ) : Prop :=
  (z= -4 ∧ a=1) ∨ (z=8/7 ∧ a=1/4) ∨ (z= -1 ∧ a=2/3)

theorem choices {z a : ℂ}
    (e : -(z-8)*a+2*(z-2)=0)
    (H2 : (10-14*z)*a+9*z*a^2+6*(z-1)=0) : Choices z a := by
  have p : 2*(z+1)*(z+4)*(7*z-8)=0 := by
    linear_combination (z-8)^2*H2-(-9*a*z^2+72*a*z-4*z^2-86*z+80)*e
  rw [mul_eq_zero,mul_eq_zero,mul_eq_zero] at p
  rcases p with ((bad|n)|q)|u
  · norm_num at bad
  · have t : z= -1 := by linear_combination n
    rw [t] at e
    exact .inr (.inr ⟨t,by linear_combination e/9⟩)
  · have t : z= -4 := by linear_combination q
    rw [t] at e
    exact .inl ⟨t,by linear_combination e/12⟩
  · have t : z=8/7 := by linear_combination u/7
    rw [t] at e
    exact .inr (.inl ⟨t,by linear_combination 7*e/48⟩)

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
