import Flat87
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def x88 : Term55 :=
  .mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.inv (.atom 0)) 3)) (.atom 34)
noncomputable def y88 : Term55 := .mul (.atom 2) (.atom 35)

noncomputable def principal88 (hor : Bool) : Term55 :=
  let val := if hor then x88 else y88.neg
  .mul (.pow (.atom 0) 4) (.mul (.lit 2) (.mul (xSlot81 0) val))

end QSR.Integration.Ord.AxisField.Lower
