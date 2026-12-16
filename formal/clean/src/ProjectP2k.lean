import MoveP2k
import StepP2k
import Linear2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem projectP2k {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z X Y B E dx dy ddy A J : F)
    (ns : s≠0) (nt : t≠0) (na : a≠0) (nz : z≠0)
    (sq : s^2+4*a^2=0) (eq : s*t-4*(p+2)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0)
    (h : stepP2k a b lam w t r5 r6 r7 r8 p s z 0 X Y B E dx dy ddy=0) :
    rowP2k p t w A J X Y B E dx dy ddy=0 := by
  have nz' : s*t^2*((s*t)*z)≠0 := by
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ nt | exact pow_ne_zero _ na | norm_num
  apply (mul_eq_zero.mp (show s*t^2*((s*t)*z)*rowP2k p t w A J X Y B E dx dy ddy=0 from ?_)).resolve_left nz'
  unfold stepP2k leadingP2k coefficientP2k at h
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k] at h
  unfold rowP2k
  linear_combination s*t^2*h - (-32*E*p^3*s^2*t*z + 256*E*p^2*s^2*t*z + 384*E*p*s^2*t*z - 512*E*s^2*t*z)*hA - (0)*hJ -
    (-8*E*p^2*s^2*t^2 + 80*E*p*s^2*t^2 - 64*E*s^2*t^2 + 24*E*s*t^4*w)*sq - (8*E*p^2*s^3*t - 80*E*p*s^3*t + 64*E*s^3*t - 24*E*s^2*t^3*w - 16*E*s*t^3*z)*eq

end QSR.Integration.Ord.AxisField.Lower
