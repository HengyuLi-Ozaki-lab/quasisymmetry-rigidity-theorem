import Assembly100
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

noncomputable def diffH101 : Term55 :=
  .div (.add
    (.add (.mul (.neg (.mul (.lit 2) (vec97 2).2)) (pair97 false 0 0))
          (.mul (.neg (.mul (.lit 2) (vec97 1).2)) (pair97 false 0 1)))
    (.mul (.neg (.mul (.lit 4) (vec97 0).2))
      (.add (pair97 false 0 2) (pair97 false 1 1)))) (.atom 2)

noncomputable def diffG101 : Term55 :=
  .div (.add
    (.add (.mul (.neg (.mul (.lit 7) (vec97 0).1)) (pair97 false 1 2))
          (.mul (vec97 2).2 (pair97 true 0 1)))
    (.mul (.mul (.lit 7) (vec97 1).2) (pair97 true 0 2))) (.atom 2)

end QSR.Integration.Ord.AxisField.Lower
