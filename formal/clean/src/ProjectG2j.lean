import MoveG2j
import StepG2j
import Linear2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem projectG2j {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z X Y B E dx dy ddy A J : F)
    (ns : s≠0) (nt : t≠0) (na : a≠0) (nz : z≠0)
    (sq : s^2+4*a^2=0) (eq : s*t-8*(p+2)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(7*lam-2*r5)=0)
    (h : stepG2j a b lam w t r5 r6 r7 r8 p s z 0 X Y B E dx dy ddy=0) :
    rowG2j p t w A J X Y B E dx dy ddy=0 := by
  have nz' : s*t^2*((-16*a^2*s*t)*z)≠0 := by
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ nt | exact pow_ne_zero _ na | norm_num
  apply (mul_eq_zero.mp (show s*t^2*((-16*a^2*s*t)*z)*rowG2j p t w A J X Y B E dx dy ddy=0 from ?_)).resolve_left nz'
  unfold stepG2j leadingG2j coefficientG2j at h
  simp only [f2j,j2j,d2j,g2j,i2j,dq2j,n2j,q2j,v2j] at h
  unfold rowG2j
  linear_combination s*t^2*h - (-89600*E*a^2*p^3*s^2*t*z - 554496*E*a^2*p^2*s^2*t*z - 618496*E*a^2*p*s^2*t*z + 264192*E*a^2*s^2*t*z)*hA - (-6144*E*a^2*p^2*s*t^3*z - 15360*E*a^2*p*s*t^3*z - 6144*E*a^2*s*t^3*z)*hJ -
    (-11200*E*a^2*p^2*s^2*t^2 - 240*E*a^2*p*r6*s*t^5 - 46912*E*a^2*p*s^2*t^2 + 576*E*a^2*p*s*t^5 - 8480*E*a^2*p*s*t^4*w + 16512*E*a^2*s^2*t^2 + 288*E*a^2*s*t^5 + 2208*E*a^2*s*t^4*w + 144*E*a*b*p*r8*s*t^5 - 8832*E*a*lam*p^2*s*t^3*z + 1104*E*a*lam*p*s^2*t^4 + 96*E*a*lam*p*s*t^5*w^2 - 23040*E*a*lam*p*s*t^3*z + 672*E*a*lam*s^2*t^4 - 10752*E*a*lam*s*t^3*z + 3072*E*a*p^2*r5*s*t^3*z - 384*E*a*p*r5*s^2*t^4 + 7680*E*a*p*r5*s*t^3*z + 264*E*a*p*r7*s*t^5*w - 192*E*a*r5*s^2*t^4 + 3072*E*a*r5*s*t^3*z - 22400*E*p^3*s^3*t*z + 96*E*p^3*s*t^3*z^2 - 480*E*p^2*r6*s^2*t^4*z + 2800*E*p^2*s^4*t^2 - 138624*E*p^2*s^3*t*z + 1140*E*p^2*s^2*t^4*z - 16960*E*p^2*s^2*t^3*w*z + 17120*E*p^2*s*t^3*z^2 + 60*E*p*r6*s^3*t^5 - 960*E*p*r6*s^2*t^4*z + 11728*E*p*s^4*t^2 - 144*E*p*s^3*t^5 + 2120*E*p*s^3*t^4*w - 154624*E*p*s^3*t*z + 764*E*p*s^2*t^4*z - 29504*E*p*s^2*t^3*w*z + 63744*E*p*s*t^3*z^2 - 4128*E*s^4*t^2 - 72*E*s^3*t^5 - 552*E*s^3*t^4*w + 66048*E*s^3*t*z - 2584*E*s^2*t^4*z + 8832*E*s^2*t^3*w*z + 59776*E*s*t^3*z^2)*sq - (-144*E*a*b*p*r8*s^2*t^4 - 1104*E*a*lam*p*s^3*t^3 - 96*E*a*lam*p*s^2*t^4*w^2 - 672*E*a*lam*s^3*t^3 + 384*E*a*p*r5*s^3*t^3 - 264*E*a*p*r7*s^2*t^4*w + 192*E*a*r5*s^3*t^3 - 2800*E*p^2*s^5*t + 12*E*p^2*s^3*t^3*z - 60*E*p*r6*s^4*t^4 - 11728*E*p*s^5*t + 144*E*p*s^4*t^4 - 2120*E*p*s^4*t^3*w + 2116*E*p*s^3*t^3*z + 4128*E*s^5*t + 72*E*s^4*t^4 + 552*E*s^4*t^3*w + 3736*E*s^3*t^3*z)*eq

end QSR.Integration.Ord.AxisField.Lower
