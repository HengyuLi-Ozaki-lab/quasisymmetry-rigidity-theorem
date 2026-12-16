import EndW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

variable {F : Type} [Field F] [CharZero F] {R C a z y : F}

theorem largePW1j (nc : C≠0) (free : (y+R)*(y+2*R-2)≠0)
    (p : C*((2*R^2-2*R)*1+2*(R-1)*y+y*(y+R))+R*a^2*0=0) : False := by
  apply mul_ne_zero nc free
  linear_combination p

theorem smallPW1j (pr : PosIW1i R) (nc : C≠0) (sq : C^2 = -4*a^2)
    (p : C*((2*R^2-2*R)*z+2*(R-1)*((2-R)*z)+2*(2-R)*z)+R*a^2*1=0) : 8*z=C := by
  apply mul_left_cancel₀ (mul_ne_zero (nonzeroIW1i pr) nc)
  linear_combination 4*p-R*sq

theorem stopPW1j (pr : PosIW1i R) (nc : C≠0)
    (p : 8*z=C) (h : 8*z*(R-1)*(R+4)=C*(R-4)) : False := by
  obtain ⟨s,hs,rfl⟩ := pr
  have n : (s:F)+2≠0 := by
    have b : ((s+2:ℚ):F) ≠ 0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at b
    exact b
  apply mul_ne_zero (mul_ne_zero nc (show (s:F)≠0 from Rat.cast_ne_zero.mpr hs.ne')) n
  linear_combination h-((s:F)-1)*(s+4)*p

end QSR.Integration.Ord.AxisField.Lower
