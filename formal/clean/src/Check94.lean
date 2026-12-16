import Assembly93
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

/-- Keep all terms of order at least k⁴/η, taking ηk² and 1/k small. -/
noncomputable def rem94 : Term55 :=
  let D := dot81 r81 r81
  let z := Term55.add (.sub (.mul (.lit 2) D.der.der) (.mul (.mul (.lit 4) X74) D.der))
    (.mul (.mul (.lit 5) W74) D.der)
  .sub (.sub (.mul (.lit 2) P81) z)
    (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.pow (.atom 0) 2)) X74.der)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 180000 in
theorem support94 : check81 4 1 (runCode rem94) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
