import Common2k
import StepG2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem expandG2k {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0) :
    8*(firstG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))+r*E*forceG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))) =
      r*stepG2k a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy := by
  have out : 8*firstG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) =
      r*((-16*a^2*s*t)*z*leadingG2k p r X Y B dx dy ddy) := by
    unfold firstG2j leadingG2k
    simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k]
    linear_combination (16*B*X*r^2*s*t*z - 104*B*p^2*r*s*t*z + 888*B*p*r*s*t*z + 64*X*a^2*r*t^2 + 64*X*p*r*s*t*z - 16*X*r*s^2*t^2 + 128*X*r*s*t*z - 416*a^2*p^2*t^2 + 3552*a^2*p*t^2 - 416*p^3*s*t*z + 104*p^2*s^2*t^2 + 2720*p^2*s*t*z - 888*p*s^2*t^2 + 7104*p*s*t*z)*sq + (16*X*r*s^3*t - 104*p^2*s^3*t + 888*p*s^3*t)*eq
  have coef : forceG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) = coefficientG2k a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) := rfl
  rw [coef,mul_add,out,stepG2k]
  ring


end QSR.Integration.Ord.AxisField.Lower
