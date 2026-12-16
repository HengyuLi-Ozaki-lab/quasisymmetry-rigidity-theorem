import LinesBG
import GridBBG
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
theorem testJetB :
    zeroCheck (QuadBG.cut (subHW1j (reducedBG gridB0 gridB1 gridB2) lineB.val)).val.code=true :=
  by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
