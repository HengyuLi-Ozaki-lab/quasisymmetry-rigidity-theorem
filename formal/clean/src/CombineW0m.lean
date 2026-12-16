import FinalW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f


theorem combineW0m {F : Type} [Field F] (e k t w co d l r f u0 u1 u2 u3 u4 u5 u6 lin err : F)
    (ne : e≠0) (nk : k≠0) (kt : k*t=1)
    (high : e^6*d + e*k*t*(e^5*l) + e*k*t^3*(e^5*r) = (e*k)^2*(lin+err))
    (main : co+t^2*d+t^2*l+t^4*r+k^2*w^3*f+u0+u1+u2+u3+u4+u5+u6=0) :
    e*k^2*((e*w)^3*f)= -(e^4*co + lin + err + e^4*u0 + e^4*u1 + e^4*u2 +
      e^4*u3 + e^4*u4 + e^4*u5 + e^4*u6) := by
  have hv : e^4*(t^2*d+t^2*l+t^4*r)=lin+err := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination t^2*high +
      ((k*t+1)*e^2*(lin+err)-e^6*t^2*l-e^6*t^4*r)*kt
  linear_combination e^4*main-hv

noncomputable def amountW0m {F : Type} [Field F] (R a A T K₀ : F) : F :=
  4*R*a^2*((22*R^4+978*R^3+2732*R^2+2768*R+992)*A*T +
        (31*R^3+61*R^2+38*R)*K₀ + (120*R^3+716*R^2+1028*R+496)*a^2)

theorem clearW0m {F : Type} [Field F] (R a A T K₀ : F)
    (eq0 : (8*R^2-2*R-4)*K₀+(5*R^2+100*R+56)*a^2=0)
    (eq1 : 4*(R+1)*(8*R^2-2*R-4)*A*T=(5*R^2+16*R+8)*a^2) :
    (8*R^2-2*R-4)*amountW0m R a A T K₀ =
      18*R^2*(R+2)*(185*R^3+378*R^2+216*R+32)*a^4 := by
  unfold amountW0m
  linear_combination 4*R*a^2*(31*R^3+61*R^2+38*R)*eq0+
    R*a^2*(22*R^3+956*R^2+1776*R+992)*eq1

theorem nonzeroW0m {F : Type} [Field F] [CharZero F] {R a A T K₀ : F} (pr : PosIW1i R) (na : a≠0)
    (eq0 : (8*R^2-2*R-4)*K₀+(5*R^2+100*R+56)*a^2=0)
    (eq1 : 4*(R+1)*(8*R^2-2*R-4)*A*T=(5*R^2+16*R+8)*a^2) :
    amountW0m R a A T K₀≠0 := by
  have e := clearW0m R a A T K₀ eq0 eq1
  obtain ⟨u,pos,rfl⟩ := pr
  intro bad
  rw [bad,mul_zero] at e
  have p : (18*u^2*(u+2)*(185*u^3+378*u^2+216*u+32):ℚ)≠0 := by positivity
  have nz : ((18*u^2*(u+2)*(185*u^3+378*u^2+216*u+32):ℚ):F)≠0 := Rat.cast_ne_zero.mpr p
  push_cast at nz
  exact mul_ne_zero nz (pow_ne_zero 4 na) e.symm

end QSR.Integration.Ord.AxisField.Lower
