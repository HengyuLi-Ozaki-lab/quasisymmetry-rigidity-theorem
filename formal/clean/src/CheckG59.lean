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
theorem part_G59 :
    check59 4 5 3 (runCode (.sub originalG59 principalG59)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
