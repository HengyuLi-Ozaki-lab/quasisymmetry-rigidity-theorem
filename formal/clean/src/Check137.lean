import Forms137
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 990000000
set_option maxRecDepth 190000


theorem testP137 : check137 2 (.add fullP133 (.mul (.lit (-1)) rowP131)) = true := by decide +kernel
theorem testM137 : check137 2 (.add fullH133 (.mul (.lit (-1)) rowM131)) = true := by decide +kernel
theorem testN137 : check137 2 (.add fullG133 (.mul (.lit (-1)) rowN131)) = true := by decide +kernel
theorem testfirst137 : check137 2 (first137) = true := by decide +kernel
theorem testsecond137 : check137 2 step137 = true := by decide +kernel


theorem testClose137 : check137 2 close137 = true := by decide +kernel
theorem goodJ137 : good131 j137 = true := by decide +kernel
theorem goodS137 : good131 s137 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
