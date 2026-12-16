import ExpandDeepW0m
import ExpandRightW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

theorem linearBridgeW0m {L : Type} [Field L] (a C B X E F G I t i0 i1 i2 i3 : L)
    (hc : C^2= -4*a^2) :
    let y0 := C*(X-B)
    let y1 := C*(E+B^2)
    let y2 := C*(F-2*B^3)
    let b1 := y0
    let b2 := y1-2*X*y0-2*B*b1
    let b3 := y2-4*X*y1+(4*X^2-2*E)*y0+4*B^2*b1-2*B*b2
    linearW0m a C B X E F G (I*i0+t^3*a^2)
      (I*i1+t^3*(-C*b1-2*a^2*X))
      (I*i2+t^3*(-C*b2+a^2*(4*X^2-2*E)))
      (I*i3+t^3*(-C*b3+a^2*(-8*X^3+12*X*E-2*F))) +
      t^3*baseW0m a C B X E F G=I*linearW0m a C B X E F G i0 i1 i2 i3 := by
  intro y0 y1 y2 b1 b2 b3
  unfold linearW0m baseW0m b3 b2 b1 y0 y1 y2
  linear_combination t^3*(-832*B^5*C*a^2 + 1328*B^4*C*X*a^2 - 4104*B^3*C*E*a^2 + 8944*B^3*C*X^2*a^2 + 15280*B^2*C*E*X*a^2 - 408*B^2*C*F*a^2 - 29232*B^2*C*X^3*a^2 - 240*B*C*E^2*a^2 - 20456*B*C*E*X^2*a^2 + 680*B*C*F*X*a^2 + 48*B*C*G*a^2 + 29072*B*C*X^4*a^2 + 144*C*E^2*X*a^2 - 144*C*E*F*a^2 + 9376*C*E*X^3*a^2 - 416*C*F*X^2*a^2 - 48*C*G*X*a^2 - 9088*C*X^5*a^2)*hc

end QSR.Integration.Ord.AxisField.Lower
