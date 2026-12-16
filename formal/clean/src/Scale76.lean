import Data76
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def mix76 {F : Type} [Field F] (c x d f v p z l n : F) : F :=
  4*(l*(p+c*d)-2*(l*v+c*d*z)*x+n*v+c*f*z)

theorem scaleP76 {F : Type} [Field F] (s e a c w j x d f v p q : F)
    (rel : c^2 = -4*a^2) :
    s * (e^3*(pp76 a x d f v p q + ps76 a w j x d f v p)) =
    mix76 c (e*x) (e^2*d) (e^3*f) (e*v) (e^2*p) (s*(v-c*x))
      (s*(e*(p-c*d))) (s*(e^2*(q-c*f))) +
      s*ps76 a w (e*j) (e*x) (e^2*d) (e^3*f) (e*v) (e^2*p) := by
  unfold pp76 ps76 mix76
  linear_combination 4*s*e^3*(d^2-2*d*x^2+f*x)*rel

theorem scaleH76 {F : Type} [Field F] (e a c w j x d f g v p q r : F) :
    e^4*(hh76 a x d f g v p q r + hs76 a w j x d f v p q r) =
    hh76 a (e*x) (e^2*d) (e^3*f) (e^4*g) (v-c*x)
      (e*(p-c*d)) (e^2*(q-c*f)) (e^3*(r-c*g)) +
    hs76 a w (e*j) (e*x) (e^2*d) (e^3*f) (e*v) (e^2*p) (e^3*q) (e^4*r) := by
  unfold hh76 hs76
  ring

end QSR.Integration.Ord.AxisField.Lower
