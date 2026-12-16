import Common2j
import StepG2j
import FormsG2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem expandG2j {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(8*(p+2)+r*B)*z=0) :
    8*(firstG2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))+r*E*forceG2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))) =
      r*stepG2j a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy := by
  have out : 8*firstG2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) =
      r*((-16*a^2*s*t)*z*leadingG2j p r X Y B dx dy ddy) := by
    unfold firstG2j leadingG2j
    simp only [f2j,j2j,d2j,g2j,i2j,dq2j,n2j,q2j,v2j]
    linear_combination (16*B*X*r^2*s*t*z - 120*B*p^2*r*s*t*z + 824*B*p*r*s*t*z - 64*B*r*s*t*z + 64*X*a^2*r*t^2 + 128*X*p*r*s*t*z - 16*X*r*s^2*t^2 + 256*X*r*s*t*z - 480*a^2*p^2*t^2 + 3296*a^2*p*t^2 - 256*a^2*t^2 - 960*p^3*s*t*z + 120*p^2*s^2*t^2 + 4672*p^2*s*t*z - 824*p*s^2*t^2 + 12672*p*s*t*z + 64*s^2*t^2 - 1024*s*t*z)*sq + (16*X*r*s^3*t - 120*p^2*s^3*t + 824*p*s^3*t - 64*s^3*t)*eq
  have coef : forceG2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) = coefficientG2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) := rfl
  rw [coef,mul_add,out,stepG2j]
  ring


end QSR.Integration.Ord.AxisField.Lower
