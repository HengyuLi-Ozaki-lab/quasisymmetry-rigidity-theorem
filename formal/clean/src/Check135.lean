import Mask135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 990000000
set_option maxRecDepth 190000


theorem testP135 : check135 1 3 true (.add fullP133 (.mul (.lit (-1)) rowP131)) = true := by decide +kernel
theorem testM135 : check135 1 3 true (.add fullH133 (.mul (.lit (-1)) rowM131)) = true := by decide +kernel
theorem testN135 : check135 1 3 true (.add fullG133 (.mul (.lit (-1)) rowN131)) = true := by decide +kernel
theorem testfirst135 : check135 1 3 true (first131) = true := by decide +kernel
theorem testsecond135 : check135 1 3 true (second131) = true := by decide +kernel
theorem testNF135 : check135 0 0 false (.add rowNF131 (.mul (.lit (-1)) (.lit 0))) = true := by decide +kernel
theorem testNL135 : check135 0 0 false (.add rowNL131 (.mul (.lit (-1)) (.mul (.lit 6) (.atom 2)))) = true := by decide +kernel
theorem testNU135 : check135 0 0 false (.add rowNU131 (.mul (.lit (-1)) (.mul (.lit (-24)) (.atom 2)))) = true := by decide +kernel
theorem testRF135 : check135 0 0 false (.add rowRF131 (.mul (.lit (-1)) (.lit 4))) = true := by decide +kernel
theorem testRU135 : check135 0 0 false (.add rowRU131 (.mul (.lit (-1)) (.lit 24))) = true := by decide +kernel
theorem testRS135 : check135 0 0 false (.add rowRS131 (.mul (.lit (-1)) (.lit (-4)))) = true := by decide +kernel
theorem testV135 : check135 0 0 false (.add pivot131 (.mul (.lit (-1)) (.lit 2))) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
