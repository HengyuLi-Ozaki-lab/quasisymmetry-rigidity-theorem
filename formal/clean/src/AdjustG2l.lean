import DeltaG2l
import FormsG2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def adjustG2l {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy w1 w2 w3 : F) : F :=
  s*t^2*((-16*a^2*s*t)*z)*quadG2k p r X Y B dx dy + deltaG2l a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy +
    4*s*t^2*thirdG2l a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) w1 w2 w3

theorem adjustG2l_eq (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy w1 w2 w3 A J : K)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    4*s*t^2*(2*(firstG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) + r*forceG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)))+
      r^2*thirdG2l a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) w1 w2 w3) =
    r*(s*t^2*((-16*a^2*s*t)*z)*rowG2k p t w A J X Y B 1 dx dy ddy +
       r*adjustG2l a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy w1 w2 w3) := by
  have ex := expandG2k a b lam w t r5 r6 r7 r8 p s z r X Y B 1 dx dy ddy sq eq
  rw [mul_one] at ex
  have spl := splitG2k 1 a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J
  rw [deltaG2l_spec a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J sq eq hA hJ] at spl
  unfold adjustG2l
  linear_combination s*t^2*ex + r*spl

end QSR.Integration.Ord.AxisField.Lower
