import FrontBE
import JudgeBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}
noncomputable def mulK : Form65 :=
    (.mul (.mul (.lit (-1)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))

noncomputable def mulG : Form65 :=
    (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 13) 2) (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (-147744)) (powHW1j (.atom 12) 3))
    (.mul (.atom 11) (.add (.mul (.lit (-28008)) (powHW1j (.atom 12) 2))
    (.mul (.atom 11) (.add (.mul (.lit (640)) (.atom 11))
    (.mul (.lit (4500)) (.atom 12)))))))
    (.mul (.atom 2) (.mul (.atom 13) (.mul (.atom 14) (.add (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.lit (16560)) (powHW1j (.atom 12) 2))
    (.mul (.atom 11) (.add (.mul (.lit (2160)) (.atom 12))
    (.mul (.lit (292)) (.atom 11)))))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.mul (.mul (.lit (-1741824)) (powHW1j (.atom 2) 2)) (.mul (.atom 9) (.mul (.atom 10) (.atom 13))))
    (.mul (.atom 14) (.add (.mul (powHW1j (.atom 10) 2) (.add (.mul (.lit (3932)) (.atom 11))
    (.add (.mul (.lit (7008)) (.atom 12))
    (.mul (.mul (.lit (-3360)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14)))))))
    (.mul (.atom 9) (.add (.mul (.atom 1) (.add (.mul (.lit (-4320)) (.atom 11))
    (.mul (.lit (29376)) (.atom 12))))
    (.mul (.atom 14) (.add (.add (.add (.mul (.lit (-31464)) (.atom 11))
    (.mul (.lit (106416)) (.atom 12)))
    (.mul (.atom 9) (.add (.mul (.lit (-411552)) (.atom 14))
    (.mul (.lit (-378432)) (.atom 1)))))
    (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 10) (.mul (.atom 13) (.add (.mul (.lit (95040)) (.atom 1))
    (.mul (.lit (-138912)) (.atom 14))))))))))))))))))))))))

noncomputable def mulB : Form65 :=
    (.add (.add (.mul (.lit (-296784)) (powHW1j (.atom 12) 3))
    (.mul (.atom 11) (.add (.mul (.lit (15768)) (powHW1j (.atom 12) 2))
    (.mul (.atom 11) (.add (.mul (.lit (663)) (.atom 11))
    (.mul (.lit (15696)) (.atom 12)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.mul (.lit (-126144)) (powHW1j (.atom 12) 2))
    (.mul (.atom 11) (.add (.mul (.lit (-5304)) (.atom 11))
    (.mul (.lit (-125568)) (.atom 12)))))
    (.mul (.atom 14) (.add (.mul (.atom 9) (.add (.mul (.lit (42432)) (.atom 11))
    (.mul (.lit (1004544)) (.atom 12))))
    (.mul (.atom 14) (.add (.mul (.lit (-339456)) (powHW1j (.atom 9) 2))
    (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 13) 2) (.add (.mul (.lit (-735696)) (.atom 12))
    (.add (.mul (.lit (-84024)) (.atom 11))
    (.mul (.lit (652320)) (.mul (.atom 9) (.atom 14)))))))))))))))

noncomputable def frontG : Form65 :=
    (.add (.mul (.mul (.lit (576)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.lit (1728)) (.atom 12))
    (.mul (.lit (288)) (.atom 11))))

noncomputable def tailG : Form65 :=
    (subHW1j g frontG)

theorem checkFrontG : ZeroBE.near 2 1 0 tailG=true := by decide +kernel

noncomputable def frontB : Form65 :=
    (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 13) 2) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (-1536)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (-192)) (.atom 11))))))

noncomputable def tailB : Form65 :=
    (subHW1j b frontB)

theorem checkFrontB : ZeroBE.near 4 1 0 tailB=true := by decide +kernel

noncomputable def frontC : Form65 :=
    (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 13) 2) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (19035648)) (powHW1j (.atom 12) 3))
    (.mul (powHW1j (.atom 2) 2) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (.mul (powHW1j (.atom 14) 3) (.add (.mul (.lit (28366848)) (.atom 12))
    (.mul (.lit (-56733696)) (.mul (.atom 9) (.atom 14))))))))))))

noncomputable def tailC : Form65 :=
    (subHW1j leadC frontC)

theorem checkFrontC : ZeroBE.near 8 1 1 tailC=true := by decide +kernel

noncomputable def frontK : Form65 :=
    (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 13) 2) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (114213888)) (powHW1j (.atom 12) 4))
    (.mul (powHW1j (.atom 2) 2) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (.mul (powHW1j (.atom 14) 3) (.add (.mul (.lit (110481408)) (powHW1j (.atom 12) 2))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (-594542592)) (.atom 12))
    (.mul (.lit (747159552)) (.mul (.atom 9) (.atom 14)))))))))))))))

noncomputable def tailK : Form65 :=
    (subHW1j (subHW1j (subHW1j (.mul mulK leadK) (.mul mulG g)) (.mul mulB b)) frontK)

theorem checkFrontK : ZeroBE.near 10 2 1 tailK=true := by decide +kernel


end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
