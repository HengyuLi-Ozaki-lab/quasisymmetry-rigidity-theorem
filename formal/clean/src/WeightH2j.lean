import FormsH2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem weightH2j (a b lam w t r5 r6 r7 r8 x p f j y v g i e : K) :
    e^6*unscaledH2j a b lam w t r5 r6 r7 r8 x p f j y v g i =
    scaledH2j a b lam w (e*t) r5 r6 r7 r8 (e^1*x) (e^2*p) (e^3*f) (e^4*j) (e^1*y) (e^2*v) (e^3*g) (e^4*i) e := by
  unfold unscaledH2j scaledH2j
  ring

end QSR.Integration.Ord.AxisField.Lower
