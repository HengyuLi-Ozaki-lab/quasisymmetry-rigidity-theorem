import Ops0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 950000000
set_option maxRecDepth 220000
attribute [local instance] czW1f

theorem scale {L : Type} [Field L] (a c l w p5 p6 p7 p8 k t x d f v p q : L) :
    (k^2)^4 * directPW1i a c l w p5 p6 p7 p8 k t x d f v p q =
      full a c l p5 p6 p7 p8 (k^2) (k^2*w) (k^2*t^2) x d f (k^2*v) (k^2*p) (k^2*q) := by
  unfold directPW1i full
  ring

end QSR.Integration.Ord.AxisField.Lower.Time0t
