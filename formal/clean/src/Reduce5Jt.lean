import DataJt

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TenJet
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f


theorem relation5 : test ((linear den5 cut5 f5 f2).term Term55.atom) (p5.term shift)=true :=
  by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.TenJet
