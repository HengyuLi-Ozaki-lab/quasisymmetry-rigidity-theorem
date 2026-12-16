import Bound106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 165000000
set_option maxRecDepth 16000

noncomputable def topP106 : Term55 :=
  .add drive100 (.mul area100 (pair97 true 0 1))

noncomputable def topH106 : Term55 :=
  .add (.add face97H diffH101)
    (.add (.mul part101H2 (pair97 false 0 2))
      (.add (.mul part101H3 (pair97 false 1 1)) (.mul part101H5 (pair97 true 0 2))))

noncomputable def topG106 : Term55 :=
  .add (.add face97G diffG101)
    (.add (.add (.mul part101G3 (pair97 false 0 3)) (.mul part101G5 (pair97 false 1 2)))
      (.add (.mul part101G8 (pair97 true 0 3)) (.mul part101G9 (pair97 true 1 2))))

theorem outer106 : check106 4 0 (runCode outer100) = true := by decide +kernel
theorem bound106H0 : check106 4 1 (runCode part101H0) = true := by decide +kernel
theorem bound106H1 : check106 4 0 (runCode part101H1) = true := by decide +kernel
theorem bound106H4 : check106 4 0 (runCode part101H4) = true := by decide +kernel
theorem bound106G0 : check106 4 2 (runCode part101G0) = true := by decide +kernel
theorem bound106G1 : check106 4 1 (runCode part101G1) = true := by decide +kernel
theorem bound106G2 : check106 4 0 (runCode part101G2) = true := by decide +kernel
theorem bound106G4 : check106 4 0 (runCode part101G4) = true := by decide +kernel
theorem bound106G6 : check106 4 1 (runCode part101G6) = true := by decide +kernel
theorem bound106G7 : check106 4 0 (runCode part101G7) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower

