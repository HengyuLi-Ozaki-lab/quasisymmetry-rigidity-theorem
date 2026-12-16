import DataJt

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TenJet
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f


theorem sylvester5 : test ((linear left5 right5 p3 p5).term Term55.atom)
    (.mul (.lit scale5) (r5.term Term55.atom))=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.TenJet
