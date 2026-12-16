import MoveH2j
import StepH2j
import Linear2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem projectH2j {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z X Y B E dx dy ddy A J : F)
    (ns : s≠0) (nt : t≠0) (na : a≠0) (nz : z≠0)
    (sq : s^2+4*a^2=0) (eq : s*t-8*(p+2)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(7*lam-2*r5)=0)
    (h : stepH2j a b lam w t r5 r6 r7 r8 p s z 0 X Y B E dx dy ddy=0) :
    rowH2j p t w A J X Y B E dx dy ddy=0 := by
  have nz' : s*t^2*((-6*a^2*t)*z)≠0 := by
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ nt | exact pow_ne_zero _ na | norm_num
  apply (mul_eq_zero.mp (show s*t^2*((-6*a^2*t)*z)*rowH2j p t w A J X Y B E dx dy ddy=0 from ?_)).resolve_left nz'
  unfold stepH2j leadingH2j coefficientH2j at h
  simp only [f2j,j2j,d2j,g2j,i2j,dq2j,n2j,q2j,v2j] at h
  unfold rowH2j
  linear_combination s*t^2*h - (768*E*a^2*p^3*s*t*z - 9216*E*a^2*p*s*t*z - 12288*E*a^2*s*t*z)*hA - (0)*hJ -
    (96*E*a^2*p^2*s*t^2 - 192*E*a^2*p*s*t^2 - 768*E*a^2*s*t^2 + 192*E*p^3*s^2*t*z - 24*E*p^2*s^3*t^2 + 480*E*p^2*s*t^3*w*z + 48*E*p*s^3*t^2 - 60*E*p*s^2*t^4*w - 2304*E*p*s^2*t*z + 2304*E*p*s*t^3*w*z + 192*E*s^3*t^2 - 168*E*s^2*t^4*w - 3072*E*s^2*t*z + 2688*E*s*t^3*w*z)*sq - (24*E*p^2*s^4*t - 48*E*p*s^4*t + 60*E*p*s^3*t^3*w - 192*E*s^4*t + 168*E*s^3*t^3*w)*eq

end QSR.Integration.Ord.AxisField.Lower
