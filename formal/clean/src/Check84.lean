import Cost84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
 
set_option maxHeartbeats 4000000000
set_option maxRecDepth 225000
theorem support84P : check84 2 2 1 (runCode (.sub P81 (principal84 2 true))) = true := by decide +kernel
theorem support84G : check84 2 4 2 (runCode (.sub G81 principalG84)) = true := by decide +kernel
theorem support84D : check84 2 3 1 (runCode (.sub P81.der (principal84 3 true))) = true := by decide +kernel
theorem support84H : check84 2 3 1 (runCode (.sub H81 (principal84 3 false))) = true := by decide +kernel
theorem support84M : check84 4 4 1 (runCode (.sub P81.der.der (principal84 4 true))) = true := by decide +kernel
theorem support84N : check84 4 4 1 (runCode (.sub H81.der (principal84 4 false))) = true := by decide +kernel
theorem support84L : check84 4 5 1 (runCode (.sub P81.der.der.der (principal84 5 true))) = true := by decide +kernel
theorem support84T : check84 4 5 1 (runCode (.sub H81.der.der (principal84 5 false))) = true := by decide +kernel
end QSR.Integration.Ord.AxisField.Lower
