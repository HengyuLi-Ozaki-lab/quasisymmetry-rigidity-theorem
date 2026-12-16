import Cost86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

noncomputable def face86P0 : Term55 :=
  (.add (.mul (.lit 2) (.mul (.atom 2) null82)) (.add (.mul (.mul (.neg (.lit 7)) (xSlot81 1)) (.mul (.pow (.atom 0) 2) (.pow (xSlot81 0) 2))) (.mul (.mul (.lit 2) (.atom 2)) (.mul (xSlot81 2) (xSlot81 0)))))

noncomputable def face86P1 : Term55 :=
  (.add (.add (.mul (.mul (.neg (.lit 16)) (.pow (.atom 0) 2)) (.mul (xSlot81 0) (.pow (xSlot81 1) 2))) (.mul (.mul (.lit 2) (.atom 2)) (.mul (xSlot81 0) (xSlot81 3)))) (.add (.mul (.mul (.lit 6) (.atom 2)) (.mul (xSlot81 1) (xSlot81 2))) (.add (.mul (.mul (.lit 6) (.atom 2)) (.mul (z77 1) (z77 2))) (.mul (.mul (.lit 10) (.pow (.atom 0) 2)) (.mul (xSlot81 0) (.pow (z77 1) 2))))))

noncomputable def face86P2 : Term55 :=
  (.add (.add (.mul (.neg (.lit 16)) (.mul (.pow (.atom 0) 2) (.pow (xSlot81 1) 3))) (.add (.mul (.lit 6) (.mul (.atom 2) (.pow (xSlot81 2) 2))) (.mul (.lit 6) (.mul (.atom 2) (.pow (z77 2) 2))))) (.add (.add (.mul (.mul (.lit 2) (xSlot81 4)) (.mul (.atom 2) (xSlot81 0))) (.mul (.mul (.lit 8) (.atom 2)) (.mul (xSlot81 1) (xSlot81 3)))) (.add (.mul (.mul (.lit 8) (.atom 2)) (.mul (z77 1) (z77 3))) (.mul (.mul (.lit 20) (xSlot81 1)) (.mul (.pow (.atom 0) 2) (.pow (z77 1) 2))))))

noncomputable def face86P3 : Term55 :=
  (.add (.add (.mul (.mul (.lit 2) (xSlot81 5)) (.mul (.atom 2) (xSlot81 0))) (.mul (.mul (.lit 10) (xSlot81 4)) (.mul (.atom 2) (xSlot81 1)))) (.add (.mul (.mul (.lit 10) (z77 4)) (.mul (.atom 2) (z77 1))) (.add (.mul (.mul (.lit 20) (.atom 2)) (.mul (xSlot81 2) (xSlot81 3))) (.mul (.mul (.lit 20) (.atom 2)) (.mul (z77 2) (z77 3))))))

noncomputable def face86H0 : Term55 :=
  (.add (.add (.mul (.mul (.neg (.lit 2)) (.atom 2)) (.mul (xSlot81 1) (z77 2))) (.mul (.mul (.neg (.lit 2)) (.atom 2)) (.mul (z77 3) (xSlot81 0)))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (xSlot81 2) (z77 1))) (.mul (.mul (.neg (.lit 15)) (xSlot81 1)) (.mul (.pow (.atom 0) 2) (.mul (z77 1) (xSlot81 0))))))

noncomputable def face86H1 : Term55 :=
  (.add (.add (.mul (.lit 4) (.mul (.pow (.atom 0) 2) (.pow (z77 1) 3))) (.mul (.mul (.neg (.lit 14)) (.pow (.atom 0) 2)) (.mul (z77 1) (.pow (xSlot81 1) 2)))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (xSlot81 1) (z77 3))) (.add (.mul (.mul (.neg (.lit 2)) (z77 4)) (.mul (.atom 2) (xSlot81 0))) (.mul (.mul (.lit 4) (.atom 2)) (.mul (z77 1) (xSlot81 3))))))

noncomputable def face86H2 : Term55 :=
  (.add (.add (.mul (.mul (.neg (.lit 6)) (z77 4)) (.mul (.atom 2) (xSlot81 1))) (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (xSlot81 2) (z77 3)))) (.add (.mul (.mul (.neg (.lit 2)) (z77 5)) (.mul (.atom 2) (xSlot81 0))) (.add (.mul (.mul (.lit 4) (.atom 2)) (.mul (z77 2) (xSlot81 3))) (.mul (.mul (.lit 6) (xSlot81 4)) (.mul (.atom 2) (z77 1))))))

noncomputable def face86G0 : Term55 :=
  (.add (.add (.mul (.neg (.lit 8)) (.mul (.pow (.atom 0) 2) (.pow (xSlot81 1) 3))) (.add (.mul (.lit 2) (.mul (.atom 2) (.pow (xSlot81 2) 2))) (.mul (.lit 2) (.mul (.atom 2) (.pow (z77 2) 2))))) (.add (.mul (xSlot81 1) (.mul (.pow (.atom 0) 2) (.pow (z77 1) 2))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (xSlot81 1) (xSlot81 3))) (.mul (.mul (.lit 2) (.atom 2)) (.mul (z77 1) (z77 3))))))

noncomputable def face86G1 : Term55 :=
  (.add (.add (.mul (.mul (.lit 2) (xSlot81 4)) (.mul (.atom 2) (xSlot81 1))) (.mul (.mul (.lit 2) (z77 4)) (.mul (.atom 2) (z77 1)))) (.add (.mul (.mul (.lit 6) (.atom 2)) (.mul (xSlot81 2) (xSlot81 3))) (.mul (.mul (.lit 6) (.atom 2)) (.mul (z77 2) (z77 3)))))

noncomputable def face86B0 : Term55 :=
  (.add (.add (.add (.add (.mul (.mul (.neg (.lit 60)) (.atom 2)) (.mul (.pow (xSlot81 2) 2) (.pow (xSlot81 0) 3))) (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.mul (.pow (xSlot81 1) 3) (.pow (xSlot81 0) 3)))) (.add (.mul (.mul (.lit 22) (xSlot81 4)) (.mul (.atom 2) (.pow (xSlot81 0) 4))) (.mul (.mul (.lit 72) (.atom 2)) (.mul (.pow (z77 2) 2) (.pow (xSlot81 0) 3))))) (.add (.add (.mul (.mul (.neg (.lit 288)) (.atom 2)) (.mul null82 (.mul (xSlot81 0) (.pow (xSlot81 1) 2)))) (.mul (.mul (.neg (.lit 174)) (.atom 2)) (.mul (xSlot81 2) (.mul (.pow (z77 1) 2) (.pow (xSlot81 0) 2))))) (.add (.mul (.mul (.neg (.lit 72)) (.atom 2)) (.mul (xSlot81 2) (.mul (.pow (xSlot81 1) 2) (.pow (xSlot81 0) 2)))) (.add (.mul (.mul (.lit 84) (.atom 2)) (.mul null82 (.mul (xSlot81 0) (.pow (z77 1) 2)))) (.mul (.mul (.lit 214) (.atom 2)) (.mul (z77 1) (.mul (z77 3) (.pow (xSlot81 0) 3)))))))) (.add (.add (.add (.mul (.mul (.lit 308) (.atom 2)) (.mul (xSlot81 1) (.mul (xSlot81 3) (.pow (xSlot81 0) 3)))) (.mul (.mul (.lit 1977) (xSlot81 1)) (.mul (.pow (.atom 0) 2) (.mul (.pow (z77 1) 2) (.pow (xSlot81 0) 3))))) (.add (.mul (.mul (.neg (.lit 48)) (.mul (.atom 2) null82)) (.mul (xSlot81 1) (.mul (z77 1) (z77 0)))) (.mul (.mul (.neg (.lit 48)) (.mul (.atom 2) null82)) (.mul (xSlot81 1) (.mul (z77 1) (.pow W74 2)))))) (.add (.add (.mul (.mul (.neg (.lit 48)) (.mul (.atom 3) null82)) (.mul (xSlot81 1) (.mul (z77 1) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 48) (.mul null82 (xSlot81 1))) (.mul (z77 1) (.mul (.pow (.atom 2) 3) (.pow (.inv (.atom 0)) 4))))) (.add (.mul (.mul (.lit 54) (.mul null82 W74)) (.mul (.pow (.atom 2) 2) (.mul (.pow (z77 1) 2) (.pow (.inv (.atom 0)) 2)))) (.add (.mul (.mul (.lit 474) (.mul null82 W74)) (.mul (.pow (.atom 2) 2) (.mul (.pow (xSlot81 1) 2) (.pow (.inv (.atom 0)) 2)))) (.mul (.mul (.lit 666) (.mul (.atom 2) (xSlot81 1))) (.mul (z77 1) (.mul (z77 2) (.pow (xSlot81 0) 2)))))))))

noncomputable def face86B1 : Term55 :=
  (.add (.add (.add (.add (.mul (.mul (.neg (.lit 288)) (.atom 2)) (.mul null82 (.pow (xSlot81 1) 3))) (.mul (.mul (.lit 22) (xSlot81 5)) (.mul (.atom 2) (.pow (xSlot81 0) 4)))) (.add (.mul (.mul (.lit 726) (.pow (.atom 0) 2)) (.mul (.pow (xSlot81 1) 4) (.pow (xSlot81 0) 2))) (.add (.mul (.mul (.lit 1824) (.pow (.atom 0) 2)) (.mul (.pow (z77 1) 4) (.pow (xSlot81 0) 2))) (.mul (.mul (.neg (.lit 1296)) (.atom 2)) (.mul (xSlot81 2) (.mul (xSlot81 0) (.pow (xSlot81 1) 3))))))) (.add (.add (.mul (.mul (.neg (.lit 324)) (.atom 2)) (.mul (xSlot81 1) (.mul (.pow (xSlot81 2) 2) (.pow (xSlot81 0) 2)))) (.mul (.mul (.neg (.lit 168)) (.atom 2)) (.mul (xSlot81 3) (.mul (.pow (z77 1) 2) (.pow (xSlot81 0) 2))))) (.add (.mul (.mul (.lit 36) (.atom 2)) (.mul null82 (.mul (xSlot81 1) (.pow (z77 1) 2)))) (.add (.mul (.mul (.lit 188) (.atom 2)) (.mul (xSlot81 2) (.mul (xSlot81 3) (.pow (xSlot81 0) 3)))) (.mul (.mul (.lit 278) (z77 4)) (.mul (.atom 2) (.mul (z77 1) (.pow (xSlot81 0) 3)))))))) (.add (.add (.add (.mul (.mul (.lit 358) (.atom 2)) (.mul (z77 2) (.mul (z77 3) (.pow (xSlot81 0) 3)))) (.mul (.mul (.lit 396) (xSlot81 4)) (.mul (.atom 2) (.mul (xSlot81 1) (.pow (xSlot81 0) 3))))) (.add (.mul (.mul (.lit 852) (.atom 2)) (.mul (xSlot81 3) (.mul (.pow (xSlot81 1) 2) (.pow (xSlot81 0) 2)))) (.add (.mul (.mul (.lit 882) (.atom 2)) (.mul (xSlot81 1) (.mul (.pow (z77 2) 2) (.pow (xSlot81 0) 2)))) (.mul (.mul (.lit 1248) (.atom 2)) (.mul (z77 2) (.mul (xSlot81 0) (.pow (z77 1) 3))))))) (.add (.add (.mul (.mul (.lit 8447) (.pow (.atom 0) 2)) (.mul (.pow (xSlot81 1) 2) (.mul (.pow (z77 1) 2) (.pow (xSlot81 0) 2)))) (.mul (.mul (.neg (.lit 858)) (.mul (.atom 2) (xSlot81 1))) (.mul (xSlot81 2) (.mul (xSlot81 0) (.pow (z77 1) 2))))) (.add (.mul (.mul (.lit 438) (.mul (.atom 2) (xSlot81 2))) (.mul (z77 1) (.mul (z77 2) (.pow (xSlot81 0) 2)))) (.add (.mul (.mul (.lit 1134) (.mul (.atom 2) (z77 1))) (.mul (z77 2) (.mul (xSlot81 0) (.pow (xSlot81 1) 2)))) (.mul (.mul (.lit 1858) (.mul (.atom 2) (xSlot81 1))) (.mul (z77 1) (.mul (z77 3) (.pow (xSlot81 0) 2)))))))))

end QSR.Integration.Ord.AxisField.Lower
