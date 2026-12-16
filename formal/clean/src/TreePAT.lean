import Witness166
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAT
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

noncomputable def rawTreeP : Tree2l :=
    (.add (.add (.add (.mul (.lit 120) (.mul (.pow (.leaf (.atom 2)) 4) (.pow (.leaf x0Form2j) 2)))
    (.neg (.mul (.lit 8) (.mul (.pow (.leaf (.atom 2)) 4) (.leaf x1Form2j)))))
    (.add (.neg (.mul (.mul (.lit 2) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 3)) (.mul (.pow (.leaf (.atom 4)) 2) (.pow (.leaf (.atom 14)) 2)))))
    (.add (.neg (.mul (.mul (.lit 20) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 3)) (.mul (.leaf (.atom 14)) (.leaf v0Form2j)))))
    (.mul (.mul (.lit 12) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 4)) (.pow (.leaf (.atom 14)) 2))))))
    (.add (.add (.neg (.mul (.mul (.lit 4) (.pow (.leaf (.atom 2)) 3)) (.mul (.pow (.leaf (.atom 14)) 2) (.leaf (.atom 5)))))
    (.neg (.mul (.mul (.lit 24) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 14)) (.mul (.leaf (.atom 7)) (.leaf x0Form2j))))))
    (.add (.neg (.mul (.mul (.lit 2) (.pow (.leaf (.atom 2)) 2)) (.mul (.pow (.leaf (.atom 4)) 2) (.mul (.leaf (.atom 14)) (.leaf v0Form2j)))))
    (.add (.neg (.mul (.mul (.lit 40) (.pow (.leaf (.atom 2)) 2)) (.mul (.pow (.leaf (.atom 1)) 2) (.mul (.leaf (.atom 14)) (.leaf v0Form2j)))))
    (.mul (.lit 6) (.mul (.pow (.leaf (.atom 2)) 2) (.pow (.leaf v0Form2j) 2)))))))

noncomputable def fourthTreeP : Tree2l :=
    (.add (.add (.add (.add (.neg (.mul (.lit 8) (.mul (.pow (.leaf (.atom 2)) 4) (.leaf (.atom 10)))))
    (.add (.mul (.lit 96) (.pow (.leaf (.atom 2)) 4))
    (.neg (.mul (.mul (.lit 2) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 3)) (.mul (.pow (.leaf (.atom 4)) 2) (.pow (.leaf (.atom 14)) 2)))))))
    (.add (.add (.neg (.mul (.mul (.lit 20) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 3)) (.mul (.leaf (.atom 14)) (.leaf signForm2j)))))
    (.mul (.mul (.lit 12) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 4)) (.pow (.leaf (.atom 14)) 2))))
    (.add (.neg (.mul (.mul (.lit 4) (.pow (.leaf (.atom 2)) 3)) (.mul (.pow (.leaf (.atom 14)) 2) (.leaf (.atom 5)))))
    (.neg (.mul (.mul (.lit 24) (.pow (.leaf (.atom 2)) 3)) (.mul (.leaf (.atom 14)) (.leaf (.atom 7))))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 4) (.mul (.pow (.leaf (.atom 2)) 2) (.leaf (.atom 3)))) (.mul (.mul (.leaf (.atom 4)) (.leaf (.atom 1))) (.mul (.pow (.leaf (.atom 14)) 2) (.leaf signForm2j)))))
    (.mul (.mul (.lit 4) (.mul (.pow (.leaf (.atom 2)) 2) (.leaf (.atom 3)))) (.mul (.leaf (.atom 4)) (.mul (.pow (.leaf (.atom 14)) 2) (.leaf (.atom 15))))))
    (.add (.mul (.mul (.lit 4) (.pow (.leaf (.atom 2)) 2)) (.mul (.pow (.leaf (.atom 4)) 2) (.mul (.pow (.leaf (.atom 1)) 2) (.pow (.leaf (.atom 14)) 2))))
    (.neg (.mul (.mul (.lit 2) (.pow (.leaf (.atom 2)) 2)) (.mul (.pow (.leaf (.atom 4)) 2) (.mul (.leaf (.atom 14)) (.leaf signForm2j)))))))
    (.add (.add (.neg (.mul (.mul (.lit 40) (.pow (.leaf (.atom 2)) 2)) (.mul (.pow (.leaf (.atom 1)) 2) (.mul (.leaf (.atom 14)) (.leaf signForm2j)))))
    (.mul (.mul (.lit 16) (.mul (.pow (.leaf (.atom 2)) 2) (.leaf (.atom 1)))) (.mul (.pow (.leaf (.atom 14)) 2) (.mul (.leaf (.atom 6)) (.leaf signForm2j)))))
    (.add (.neg (.mul (.mul (.lit 24) (.pow (.leaf (.atom 2)) 2)) (.mul (.leaf (.atom 1)) (.mul (.pow (.leaf (.atom 14)) 2) (.leaf signForm2j)))))
    (.mul (.mul (.lit 128) (.pow (.leaf (.atom 2)) 2)) (.mul (.leaf (.atom 1)) (.mul (.leaf (.atom 14)) (.leaf (.atom 15)))))))))
    (.add (.add (.add (.add (.neg (.mul (.mul (.lit 28) (.pow (.leaf (.atom 2)) 2)) (.mul (.leaf (.atom 1)) (.mul (.leaf (.atom 14)) (.leaf (.atom 16))))))
    (.neg (.mul (.mul (.lit 16) (.pow (.leaf (.atom 2)) 2)) (.mul (.pow (.leaf (.atom 14)) 2) (.mul (.leaf (.atom 6)) (.leaf (.atom 15)))))))
    (.add (.mul (.mul (.lit 24) (.pow (.leaf (.atom 2)) 2)) (.mul (.pow (.leaf (.atom 14)) 2) (.leaf (.atom 15))))
    (.neg (.mul (.mul (.lit 64) (.pow (.leaf (.atom 2)) 2)) (.mul (.leaf (.atom 14)) (.mul (.leaf signForm2j) (.leaf (.atom 19))))))))
    (.add (.add (.mul (.mul (.lit 8) (.pow (.leaf (.atom 2)) 2)) (.mul (.leaf (.atom 14)) (.mul (.leaf signForm2j) (.leaf (.atom 20)))))
    (.neg (.mul (.mul (.lit 8) (.mul (.leaf (.atom 2)) (.leaf (.atom 3)))) (.mul (.mul (.leaf (.atom 1)) (.pow (.leaf (.atom 14)) 2)) (.mul (.leaf (.atom 8)) (.leaf signForm2j))))))
    (.add (.neg (.mul (.mul (.lit 4) (.mul (.leaf (.atom 2)) (.leaf (.atom 3)))) (.mul (.mul (.leaf (.atom 1)) (.pow (.leaf (.atom 14)) 2)) (.mul (.leaf signForm2j) (.leaf (.atom 15))))))
    (.mul (.mul (.lit 8) (.mul (.leaf (.atom 2)) (.leaf (.atom 3)))) (.mul (.pow (.leaf (.atom 14)) 2) (.mul (.leaf (.atom 8)) (.leaf (.atom 15))))))))
    (.add (.add (.add (.mul (.mul (.lit 2) (.leaf (.atom 2))) (.mul (.leaf (.atom 3)) (.mul (.pow (.leaf (.atom 14)) 2) (.pow (.leaf (.atom 15)) 2))))
    (.neg (.mul (.mul (.lit 8) (.mul (.leaf (.atom 2)) (.leaf (.atom 4)))) (.mul (.leaf (.atom 14)) (.mul (.leaf signForm2j) (.leaf (.atom 15)))))))
    (.add (.neg (.mul (.mul (.lit 12) (.mul (.leaf (.atom 2)) (.pow (.leaf (.atom 1)) 2))) (.mul (.pow (.leaf (.atom 14)) 2) (.mul (.leaf (.atom 7)) (.leaf signForm2j)))))
    (.mul (.mul (.lit 12) (.mul (.leaf (.atom 2)) (.leaf (.atom 1)))) (.mul (.pow (.leaf (.atom 14)) 2) (.mul (.leaf (.atom 7)) (.leaf (.atom 15)))))))
    (.add (.add (.mul (.mul (.lit 8) (.pow (.leaf (.atom 1)) 3)) (.mul (.pow (.leaf (.atom 14)) 2) (.mul (.leaf signForm2j) (.leaf (.atom 15)))))
    (.neg (.mul (.mul (.lit 4) (.pow (.leaf (.atom 1)) 2)) (.mul (.pow (.leaf (.atom 14)) 2) (.pow (.leaf (.atom 15)) 2)))))
    (.add (.neg (.mul (.mul (.lit 20) (.mul (.leaf (.atom 1)) (.pow (.leaf (.atom 14)) 2))) (.mul (.leaf signForm2j) (.mul (.leaf (.atom 15)) (.leaf (.atom 19))))))
    (.mul (.mul (.lit 18) (.leaf (.atom 14))) (.mul (.leaf signForm2j) (.pow (.leaf (.atom 15)) 2))))))))

noncomputable def diffP : Form65 :=
  .add (.mul (.atom 14) gapP2l)
    (.mul (powHW1j (.atom 9) 4) (subHW1j rawTreeP.raw fourthTreeP.raw))

end QSR.Integration.Ord.AxisField.Lower.FourthAT
