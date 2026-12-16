import MoveH2k
import StepH2k
import Linear2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem projectH2k {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z X Y B E dx dy ddy A J : F)
    (ns : s≠0) (nt : t≠0) (na : a≠0) (nz : z≠0)
    (sq : s^2+4*a^2=0) (eq : s*t-4*(p+2)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0)
    (h : stepH2k a b lam w t r5 r6 r7 r8 p s z 0 X Y B E dx dy ddy=0) :
    rowH2k p t w A J X Y B E dx dy ddy=0 := by
  have nz' : s*t^2*((-6*a^2*t)*z)≠0 := by
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ nt | exact pow_ne_zero _ na | norm_num
  apply (mul_eq_zero.mp (show s*t^2*((-6*a^2*t)*z)*rowH2k p t w A J X Y B E dx dy ddy=0 from ?_)).resolve_left nz'
  unfold stepH2k leadingH2k coefficientH2k at h
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k] at h
  unfold rowH2k
  linear_combination s*t^2*h - (-192*E*a^2*p^4*s*t*z + 2304*E*a^2*p^2*s*t*z + 3072*E*a^2*p*s*t*z)*hA - (0)*hJ -
    (-48*E*a^2*p^3*s*t^2 + 96*E*a^2*p^2*s*t^2 + 384*E*a^2*p*s*t^2 - 48*E*p^4*s^2*t*z + 12*E*p^3*s^3*t^2 - 24*E*p^2*s^3*t^2 + 576*E*p^2*s^2*t*z + 240*E*p^2*s*t^3*w*z - 96*E*p*s^3*t^2 - 60*E*p*s^2*t^4*w + 768*E*p*s^2*t*z + 1152*E*p*s*t^3*w*z - 168*E*s^2*t^4*w + 1344*E*s*t^3*w*z)*sq - (-12*E*p^3*s^4*t + 24*E*p^2*s^4*t + 96*E*p*s^4*t + 60*E*p*s^3*t^3*w + 168*E*s^3*t^3*w)*eq

end QSR.Integration.Ord.AxisField.Lower
