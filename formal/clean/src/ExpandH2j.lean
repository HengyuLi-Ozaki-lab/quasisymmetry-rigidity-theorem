import Common2j
import StepH2j
import FormsH2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem expandH2j {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(8*(p+2)+r*B)*z=0) :
    8*(firstH2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))+r*E*forceH2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))) =
      r*stepH2j a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy := by
  have out : 8*firstH2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) =
      r*((-6*a^2*t)*z*leadingH2j p r X Y B dx dy ddy) := by
    unfold firstH2j leadingH2j
    simp only [f2j,j2j,d2j,g2j,i2j,dq2j,n2j,q2j,v2j]
    linear_combination (12*B*X*r^2*t*z - 144*B*p*r*t*z - 144*B*r*t*z + 96*X*p*r*t*z - 12*X*r*s*t^2 + 192*X*r*t*z - 1152*p^2*t*z + 144*p*s*t^2 - 3456*p*t*z + 144*s*t^2 - 2304*t*z)*sq + (12*X*r*s^2*t - 144*p*s^2*t - 144*s^2*t)*eq
  have coef : forceH2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) = coefficientH2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) := rfl
  rw [coef,mul_add,out,stepH2j]
  ring


end QSR.Integration.Ord.AxisField.Lower
