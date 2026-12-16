import Ops0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 950000000
set_option maxRecDepth 220000
attribute [local instance] czW1f

theorem normal {L : Type} [Field L] (a c l p5 p6 p7 p8 u Y x d f D E F r0 s0 : L)
    (e1 : D=(Y^2+a^2)*r0) (e2 : E=(Y^2+a^2)*s0) :
    full a c l p5 p6 p7 p8 u Y 1 x d f (vw D Y c u x) (pw D E Y c d u x) (qw D E F Y c d f u x) =
    (Y^2+a^2)^3 + u*(Y^2+a^2)^2*(M1 Y a l r0 x) +
    u^2*(Y^2+a^2)*(M2 Y a c d l p7 r0 s0 x) + u^3*(M3 D E F Y a c d f l p5 p6 p7 p8 u x) := by
  unfold full vw pw qw M1 M2 M3
  rw [e1,e2]
  ring

end QSR.Integration.Ord.AxisField.Lower.Time0t
