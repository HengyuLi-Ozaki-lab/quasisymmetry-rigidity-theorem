import Parts59
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

set_option maxHeartbeats 1800000000
set_option maxRecDepth 120000
theorem part_P59 :
    check59 3 3 1 (runCode (.sub originalP59 principalP59)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
