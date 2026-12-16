import Ops0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 950000000
set_option maxRecDepth 220000
attribute [local instance] czW1f
noncomputable def cubic {L : Type} [Field L] (a c l p6 p7 p8 Y R : L) : L :=
  R^3 - 2*R^2*a*l + 6*R*Y*a*p7 - 4*R*a^2*c + R*a^2*l^2 + 16*a^4*p6 - 12*a^4 + 4*a^3*c*l - 8*a^2*c*p8

noncomputable def unitLaw {L : Type} [Field L] (a c l p5 p6 p7 p8 Y u R : L) : L :=
  R^3 - 2*R^2*a*l + 6*R*Y^2*c + 6*R*Y*a*p7 + 2*R*a^2*c + R*a^2*l^2 - 12*Y^2*a^2*p6 + 4*Y^2*a^2 - Y^2*a*c*l + 9*Y^2*c^2*u + 6*Y^2*c*p8 + 4*a^4*p6 - 8*a^4 + 3*a^3*c*l + 6*a^3*l*u - 2*a^3*p5*u - 7*a^2*c^2*u - 2*a^2*c*l^2*u - 6*a^2*c*p6*u^2 - 2*a^2*c*p8 + 4*a^2*c*u^2 + a*c^2*l*u^2 + 4*c^3*u^3


theorem low {L : Type} [Field L] (a c l p5 p6 p7 p8 Y R x r0 s0 : L)
    (sq : Y^2+a^2=0) (ml : R*(Y*r0-x)=0) (ms : s0=2*Y*r0^2)
    (eq : R^3 + R^2*M1 Y a l r0 x +
      R*M2 Y a c 0 l p7 r0 s0 x + M3 0 0 0 Y a c 0 0 l p5 p6 p7 p8 0 x = 0) :
    cubic a c l p6 p7 p8 Y R = 0 := by
  rw [ms] at eq
  unfold M1 M2 M3 at eq
  unfold cubic
  linear_combination eq - (28*R*Y - 48*Y*a^2*r0 - 8*Y*a*l + 48*a^2*x)*ml - (-3*R^2*r0 + 87*R*Y^2*r0^2 - 184*R*Y*r0*x + 7*R*a^2*r0^2 + 4*R*a*l*r0 + 6*R*c + 108*R*x^2 - 28*Y*c*x - 80*Y*x^3 - 12*a^2*p6 + 4*a^2 - a*c*l - 8*a*l*x^2 - 12*a*p7*x + 6*c*p8)*sq

theorem high {L : Type} [Field L] (a c l p5 p6 p7 p8 Y u R r0 s0 : L)
    (ml : R*r0=0) (ms : R*s0=0)
    (eq : R^3 + R^2*M1 Y a l r0 0 +
      R*M2 Y a c 0 l p7 r0 s0 0 + M3 0 0 0 Y a c 0 0 l p5 p6 p7 p8 u 0 = 0) :
    unitLaw a c l p5 p6 p7 p8 Y u R = 0 := by
  unfold M1 M2 M3 at eq
  unfold unitLaw
  linear_combination eq - (25*R*Y^2 - 3*R*a^2 + 51*Y^4*r0 + 58*Y^2*a^2*r0 - 4*Y^2*a*l + 7*a^4*r0 + 4*a^3*l)*ml - (18*Y^3 - 6*Y*a^2)*ms

end QSR.Integration.Ord.AxisField.Lower.Time0t
