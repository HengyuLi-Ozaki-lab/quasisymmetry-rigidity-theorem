import MoveG2k
import StepG2k
import Linear2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem projectG2k {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z X Y B E dx dy ddy A J : F)
    (ns : s≠0) (nt : t≠0) (na : a≠0) (nz : z≠0)
    (sq : s^2+4*a^2=0) (eq : s*t-4*(p+2)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0)
    (h : stepG2k a b lam w t r5 r6 r7 r8 p s z 0 X Y B E dx dy ddy=0) :
    rowG2k p t w A J X Y B E dx dy ddy=0 := by
  have nz' : s*t^2*((-16*a^2*s*t)*z)≠0 := by
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ nt | exact pow_ne_zero _ na | norm_num
  apply (mul_eq_zero.mp (show s*t^2*((-16*a^2*s*t)*z)*rowG2k p t w A J X Y B E dx dy ddy=0 from ?_)).resolve_left nz'
  unfold stepG2k leadingG2k coefficientG2k at h
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k] at h
  unfold rowG2k
  linear_combination s*t^2*h - (7808*E*a^2*p^4*s^2*t*z + 7296*E*a^2*p^3*s^2*t*z - 152064*E*a^2*p^2*s^2*t*z - 183808*E*a^2*p*s^2*t*z + 174080*E*a^2*s^2*t*z)*hA - (768*E*a^2*p^3*s*t^3*z - 1536*E*a^2*p^2*s*t^3*z - 6144*E*a^2*p*s*t^3*z)*hJ -
    (1952*E*a^2*p^3*s^2*t^2 - 2080*E*a^2*p^2*s^2*t^2 + 480*E*a^2*p^2*s*t^4*w - 240*E*a^2*p*r6*s*t^5 - 33856*E*a^2*p*s^2*t^2 + 576*E*a^2*p*s*t^5 - 6560*E*a^2*p*s*t^4*w + 21760*E*a^2*s^2*t^2 + 288*E*a^2*s*t^5 + 4128*E*a^2*s*t^4*w + 144*E*a*b*p*r8*s*t^5 + 672*E*a*lam*p^3*s*t^3*z - 168*E*a*lam*p^2*s^2*t^4 - 384*E*a*lam*p^2*s*t^3*z + 432*E*a*lam*p*s^2*t^4 + 96*E*a*lam*p*s*t^5*w^2 - 3456*E*a*lam*p*s*t^3*z - 192*E*a*p^3*r5*s*t^3*z + 48*E*a*p^2*r5*s^2*t^4 + 384*E*a*p^2*r5*s*t^3*z - 192*E*a*p*r5*s^2*t^4 + 1536*E*a*p*r5*s*t^3*z + 264*E*a*p*r7*s*t^5*w + 1952*E*p^4*s^3*t*z - 488*E*p^3*s^4*t^2 + 1824*E*p^3*s^3*t*z + 480*E*p^3*s^2*t^3*w*z - 384*E*p^3*s*t^3*z^2 - 240*E*p^2*r6*s^2*t^4*z + 520*E*p^2*s^4*t^2 - 120*E*p^2*s^3*t^4*w - 38016*E*p^2*s^3*t*z + 672*E*p^2*s^2*t^4*z - 5600*E*p^2*s^2*t^3*w*z + 1856*E*p^2*s*t^3*z^2 + 60*E*p*r6*s^3*t^5 - 480*E*p*r6*s^2*t^4*z + 8464*E*p*s^4*t^2 - 144*E*p*s^3*t^5 + 1640*E*p*s^3*t^4*w - 45952*E*p*s^3*t*z + 784*E*p*s^2*t^4*z - 8992*E*p*s^2*t^3*w*z + 8256*E*p*s*t^3*z^2 - 5440*E*s^4*t^2 - 72*E*s^3*t^5 - 1032*E*s^3*t^4*w + 43520*E*s^3*t*z - 176*E*s^2*t^4*z + 8256*E*s^2*t^3*w*z + 6016*E*s*t^3*z^2)*sq - (-144*E*a*b*p*r8*s^2*t^4 + 168*E*a*lam*p^2*s^3*t^3 - 432*E*a*lam*p*s^3*t^3 - 96*E*a*lam*p*s^2*t^4*w^2 - 48*E*a*p^2*r5*s^3*t^3 + 192*E*a*p*r5*s^3*t^3 - 264*E*a*p*r7*s^2*t^4*w + 488*E*p^3*s^5*t - 520*E*p^2*s^5*t + 120*E*p^2*s^4*t^3*w - 96*E*p^2*s^3*t^3*z - 60*E*p*r6*s^4*t^4 - 8464*E*p*s^5*t + 144*E*p*s^4*t^4 - 1640*E*p*s^4*t^3*w + 656*E*p*s^3*t^3*z + 5440*E*s^5*t + 72*E*s^4*t^4 + 1032*E*s^4*t^3*w + 752*E*s^3*t^3*z)*eq

end QSR.Integration.Ord.AxisField.Lower
