import Parts66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

open Block59
namespace Block66
noncomputable def Ppart : Term55 :=
  .sub (.add (.mul uv (.der (.der principalP66)))
     (.mul (.add (.mul (.lit 3) uw) (.mul (.lit 2) vv)) (.der principalP66)))
    (.mul (.mul (.lit 6) vw) principalP66)
noncomputable def Hpart : Term55 :=
  .add (.mul detv (.der principalH66)) (.mul (.mul (.lit 3) detw) principalH66)
noncomputable def Gpart : Term55 :=
  .add (.mul N (.der principalG66)) (.mul (.mul (.lit 6) uv) principalG66)
noncomputable def Bpart : Term55 :=
  .sub (.sub Gpart (.mul (.pow (.inv (.atom 0)) 2) Ppart))
    (.mul (.mul (.mul (.lit 2) (.inv (.atom 2))) (.pow (.inv (.atom 0)) 2)) Hpart)
end Block66

end QSR.Integration.Ord.AxisField.Fast
