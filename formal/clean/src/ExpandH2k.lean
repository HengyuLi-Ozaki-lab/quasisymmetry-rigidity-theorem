import Common2k
import StepH2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem expandH2k {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0) :
    8*(firstH2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))+r*E*forceH2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))) =
      r*stepH2k a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy := by
  have out : 8*firstH2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) =
      r*((-6*a^2*t)*z*leadingH2k p r X Y B dx dy ddy) := by
    unfold firstH2j leadingH2k
    simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k]
    linear_combination (12*B*X*r^2*t*z + 12*B*p^2*r*t*z - 96*B*p*r*t*z - 96*B*r*t*z + 48*X*p*r*t*z - 12*X*r*s*t^2 + 96*X*r*t*z + 48*p^3*t*z - 12*p^2*s*t^2 - 288*p^2*t*z + 96*p*s*t^2 - 1152*p*t*z + 96*s*t^2 - 768*t*z)*sq + (12*X*r*s^2*t + 12*p^2*s^2*t - 96*p*s^2*t - 96*s^2*t)*eq
  have coef : forceH2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) = coefficientH2k a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) := rfl
  rw [coef,mul_add,out,stepH2k]
  ring


end QSR.Integration.Ord.AxisField.Lower
