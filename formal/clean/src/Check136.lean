import Forms136
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 990000000
set_option maxRecDepth 190000


theorem testP136 : check136 3 2 (.add fullP133 (.mul (.lit (-1)) rowP131)) = true := by decide +kernel
theorem testM136 : check136 3 2 (.add fullH133 (.mul (.lit (-1)) rowM131)) = true := by decide +kernel
theorem testN136 : check136 3 2 (.add fullG133 (.mul (.lit (-1)) rowN131)) = true := by decide +kernel
theorem testfirst136 : check136 3 2 (first131) = true := by decide +kernel
theorem testsecond136 : check136 3 2 step136 = true := by decide +kernel

theorem testCoarse136 : check136 0 1 coarse136 = true := by decide +kernel
theorem testS136 : check136 0 1 centerS136 = true := by decide +kernel
theorem testP0_136 : check136 0 1 centerP136 = true := by decide +kernel
theorem testClose136 : check136 1 2 close136 = true := by decide +kernel
theorem testRX136 : check136 0 0 (.add rx136
    (.mul (.lit (-1)) (.add (.mul (.lit 120) (.atom 12)) (.lit (-40))))) = true := by decide +kernel
theorem testRV136 : check136 0 0 (.add rv136
    (.mul (.lit (-1)) (.add (.mul (.lit 256) (.atom 12)) (.lit 88)))) = true := by decide +kernel
theorem testRZ136 : check136 0 0 (.add rz136
    (.mul (.lit (-1)) (.add (.mul (.lit (-4096)) (.atom 12)) (.lit (-1384))))) = true := by decide +kernel
theorem goodK136 : good131 K136 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
