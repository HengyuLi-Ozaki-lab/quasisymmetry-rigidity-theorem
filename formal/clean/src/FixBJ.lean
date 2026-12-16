import JetBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
noncomputable def fixC : Form65 :=
    (.mul (.mul (.lit (7962624)) (.mul (.atom 0) (powHW1j (.atom 2) 9))) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 8) (powHW1j (.atom 14) 6))))

noncomputable def fixF : Form65 :=
    (.mul (powHW1j (.atom 2) 8) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 8) (.mul (powHW1j (.atom 14) 6) (.add (.mul (.lit (-362348544)) (.mul (.atom 0) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.lit (100728832)) (.mul (powHW1j (.atom 2) 2) (.atom 13)))
    (.mul (.atom 14) (.add (.mul (.lit (573440)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-344064)) (.atom 4))
    (.mul (.lit (114688)) (.atom 5)))))))))))))

noncomputable def rowC : Form65 :=
    (.add ZeroBE.c
    fixC)

noncomputable def rowF : Form65 :=
    (.add ZeroBE.f
    fixF)

noncomputable def errC : Form65 :=
    (subHW1j resC (.mul (.lit (12)) fixC))

noncomputable def errF : Form65 :=
    (subHW1j (.add resF
    (.mul (.lit (4)) (subHW1j (D6 fixC) (.mul (.lit (12)) fixC)))) (.mul (.lit (4)) fixF))

theorem highfixC : check dblBB 9 0 9 fixC=true := by decide +kernel
theorem highfixF : check dblBB 9 0 9 fixF=true := by decide +kernel
theorem highder : check dblBB 9 0 9 (D6 fixC)=true := by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
