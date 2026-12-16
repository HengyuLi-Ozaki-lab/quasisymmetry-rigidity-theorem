import Common2j
import StepP2j
import FormsP2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem expandP2j {F : Type} [Field F] [CharZero F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(8*(p+2)+r*B)*z=0) :
    8*(firstP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))+r*E*forceP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))) =
      r*stepP2j a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy := by
  have out : 8*firstP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) =
      r*((s*t)*z*leadingP2j p r X Y B dx dy ddy) := by
    unfold firstP2j leadingP2j
    simp only [f2j,j2j,d2j,g2j,i2j,dq2j,n2j,q2j,v2j]
    linear_combination (8*p*t^2)*sq + (-8*p*s*t)*eq
  have coef : forceP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) = coefficientP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) := rfl
  rw [coef,mul_add,out,stepP2j]
  ring


end QSR.Integration.Ord.AxisField.Lower
