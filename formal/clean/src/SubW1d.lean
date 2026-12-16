import ReflectW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000


def QW1d {F : Type} [Field F] (a U J N A B : F) : Prop :=
  A^3*(-351*J*a^2*U^3-1404*J*a^2*U+4608*N-54*a^2*U^4+1584*a^2*U^2+7200*a^2)+
  A^2*B*(234*J*a^2*U^3+936*J*a^2*U-3888*N+171*a^2*U^4-1920*a^2*U^2-10416*a^2)+
  A*B^2*(-39*J*a^2*U^3-156*J*a^2*U+1056*N-96*a^2*U^4+768*a^2*U^2+4608*a^2)+
  B^3*(-96*N+15*a^2*U^4-96*a^2*U^2-624*a^2)=0

theorem subW1d {F : Type} [Field F] [CharZero F] {a b k j u y z t : F}
    (nu : 4+u^2 ≠ 0)
    (p : 2*u^2*y+2*u^2+6*u*(u*(y-3))+u*(u*(z-9*y+12))+(u*(y-3))^2+4*y^2-28*y+4*z+20=0)
    (eq :     (2*(((((((((((((((u*(u*(t-12*z-9*y^2+72*y-60)))+((4*t)*1))+(((10*(u^2))*y)*1))+((2*(u^2))*z))+((4*(u^2))*(1^3)))+(((10*u)*(u*(y-3)))*y))+(((22*u)*(u*(y-3)))*(1^2)))+(((10*u)*(u*(z-9*y+12)))*1))+((10*((u*(y-3))^2))*1))+((3*(u*(y-3)))*(u*(z-9*y+12))))-((64*(y^2))*1))+((12*y)*z))+((164*y)*(1^3)))-((36*z)*(1^2)))-(80*(1^5))))=0 ∧
    (((((((a^2)*(j^2))+(a*b))*(k^4))*((((((-24)*t)+(72*(y^2)))+((432*y)*(1^2)))+((48*z)*1))-(144*(1^4))))+((((a^2)*j)*(k^2))*((((((((((-24)*(u*(t-12*z-9*y^2+72*y-60)))-((78*(u^3))*1))-((39*(u^2))*(u*(y-3))))-(((228*u)*y)*1))+((12*u)*z))+((192*u)*(1^3)))-((144*(u*(y-3)))*y))-((468*(u*(y-3)))*(1^2)))-((252*(u*(z-9*y+12)))*1))))+((a^2)*(((((((((((24*t)-(15*(u^4)))+((278*(u^2))*y))+((2*(u^2))*(1^2)))+(((396*u)*(u*(y-3)))*1))+((82*u)*(u*(z-9*y+12))))+(94*((u*(y-3))^2)))+(304*(y^2)))-((2944*y)*(1^2)))+((280*z)*1))+(2960*(1^4)))))=0) :
    z= -y^2+7*y-5 ∧ QW1d a u (2*k^2*j+u) (a^2*(2*k^2*j+u)^2+4*a*b*k^4)
      (y-1) (3*y-5) := by
  obtain ⟨r,s⟩ := eq
  have z0 : z= -y^2+7*y-5 := by
    apply mul_left_cancel₀ nu
    linear_combination p
  refine ⟨z0,?_⟩
  rw [z0] at r s
  have t0 : t=3*y^3-14*y^2+37*y-25 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2:F) ≠ 0 by norm_num) nu)
    linear_combination r
  rw [t0] at s
  unfold QW1d
  linear_combination 8*s

end QSR.Integration.Ord.AxisField.Lower
