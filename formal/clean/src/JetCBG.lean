import LinesBG
import GridCBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
theorem testJetC :
    zeroCheck (QuadBG.cut (subHW1j (reducedBG gridC0 gridC1 gridC2) lineC.val)).val.code=true :=
  by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
