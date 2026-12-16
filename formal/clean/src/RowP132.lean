import Pack132
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 12200000000
set_option maxRecDepth 64000


noncomputable def jetP132 : Form65 :=
  (.add (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (1)))) (.add (.mul (.atom 6) (.lit (-4))) (.lit (4))))) (.mul (.atom 3) (.mul (.atom 8) (.lit (2)))))) (.add (.mul (.atom 18) (.add (.mul (.atom 18) (.mul (.atom 9) (.lit (4)))) (.mul (.atom 7) (.lit (-6))))) (.mul (.atom 19) (.add (.mul (.atom 19) (.mul (.atom 9) (.lit (4)))) (.mul (.atom 4) (.mul (.atom 4) (.lit (-1))))))))) (.add (.mul (.atom 19) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (-8))) (.lit (12))))) (.mul (.atom 2) (.add (.mul (.atom 4) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-1)))) (.lit (6)))) (.mul (.atom 5) (.lit (-2)))))))) (.add (.mul (.atom 19) (.add (.mul (.atom 19) (.add (.mul (.atom 9) (.mul (.atom 4) (.lit (-2)))) (.mul (.atom 3) (.lit (1))))) (.add (.mul (.atom 20) (.mul (.atom 9) (.lit (-2)))) (.add (.mul (.atom 11) (.mul (.atom 7) (.lit (6)))) (.mul (.atom 3) (.mul (.atom 8) (.lit (4)))))))) (.mul (.atom 18) (.add (.mul (.atom 18) (.add (.mul (.atom 9) (.mul (.atom 4) (.lit (-2)))) (.mul (.atom 3) (.lit (1))))) (.add (.mul (.atom 21) (.mul (.atom 9) (.lit (2)))) (.mul (.atom 11) (.mul (.atom 4) (.mul (.atom 4) (.lit (-1))))))))))) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (1)))) (.add (.mul (.atom 6) (.lit (2))) (.lit (-8))))) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (1)))) (.mul (.atom 7) (.lit (-6))))) (.mul (.atom 3) (.mul (.atom 8) (.lit (-4))))))) (.mul (.atom 11) (.mul (.atom 11) (.add (.mul (.atom 6) (.lit (-4))) (.lit (4))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 18) (.lit (6))) (.mul (.atom 11) (.mul (.atom 3) (.mul (.atom 8) (.lit (2))))))) (.mul (.atom 20) (.lit (2))))))) (.mul (.atom 9) (.add (.mul (.atom 19) (.add (.mul (.atom 9) (.add (.mul (.atom 18) (.mul (.atom 18) (.lit (3)))) (.mul (.atom 19) (.mul (.atom 19) (.lit (3)))))) (.add (.mul (.atom 21) (.mul (.atom 11) (.lit (2)))) (.mul (.atom 23) (.lit (4)))))) (.add (.mul (.atom 18) (.add (.mul (.atom 20) (.mul (.atom 11) (.lit (2)))) (.mul (.atom 22) (.lit (4))))) (.add (.mul (.atom 20) (.mul (.atom 20) (.lit (4)))) (.mul (.atom 21) (.mul (.atom 21) (.lit (4)))))))))) (.mul (.atom 18) (.mul (.atom 9) (.add (.mul (.atom 18) (.add (.mul (.atom 18) (.mul (.atom 11) (.lit (1)))) (.mul (.atom 20) (.lit (-4))))) (.mul (.atom 19) (.add (.mul (.atom 19) (.mul (.atom 11) (.lit (1)))) (.mul (.atom 21) (.lit (-4)))))))))

noncomputable def rhsP132 : Term55 :=
  .mul (.mul (.lit 2) (.mul (.pow (raw132 9) 1) (.pow (.atom 2) 1))) P81

theorem eqP132 : compare132 jetP132 rhsP132 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
