import QuadBG
import ChartBG
import SolveBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
noncomputable def gridY0 : Form65 :=
    (.add (.mul (.mul (.lit (-1146617856)) (.atom 2)) (.mul (.atom 10) (.mul (.atom 13) (powHW1j (.atom 14) 3))))
    (.mul (.mul (.lit (-6879707136)) (.atom 2)) (.mul (.atom 12) (powHW1j (.atom 14) 3))))

noncomputable def gridY1 : Form65 :=
    (.mul (.atom 2) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 10) (.mul (.atom 14) (.add (.add (.mul (.lit (-9172942848)) (.atom 9))
    (.mul (.lit (-4586471424)) (powHW1j (.atom 10) 2)))
    (.mul (.atom 12) (.lit (9172942848))))))
    (.mul (.atom 13) (.add (.mul (.lit (-68797071360)) (.mul (.atom 1) (.atom 9)))
    (.mul (.atom 14) (.add (.add (.mul (.lit (2293235712)) (.atom 9))
    (.mul (.lit (-859963392)) (.atom 12)))
    (.mul (.atom 10) (.add (.mul (.lit (1719926784)) (.atom 10))
    (.mul (.lit (-143327232)) (.atom 13)))))))))))

noncomputable def gridY2 : Form65 :=
    (.mul (.atom 2) (.add (.add (.add (.mul (.mul (.lit (-1146617856)) (.atom 9)) (.mul (.atom 12) (powHW1j (.atom 14) 3)))
    (.mul (.lit (2293235712)) (.mul (powHW1j (.atom 12) 2) (powHW1j (.atom 14) 3))))
    (.mul (.atom 13) (.mul (.atom 13) (.add (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (-1146617856)) (.mul (.atom 1) (.atom 9)))
    (.mul (.atom 14) (.add (.mul (.lit (1051066368)) (.atom 9))
    (.mul (.lit (-143327232)) (.atom 12))))))
    (.mul (.atom 0) (.mul (.atom 9) (.add (.mul (.lit (-55037657088)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.lit (-4586471424)) (.mul (.atom 4) (.atom 14)))
    (.mul (.lit (1146617856)) (.mul (.atom 5) (.atom 14))))))))))))
    (.mul (.atom 10) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 13) (.add (.add (.mul (.mul (.lit (4586471424)) (.atom 0)) (.mul (.atom 4) (.atom 9)))
    (.mul (.lit (73383542784)) (.mul (.atom 1) (.atom 9))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-14714929152)) (.atom 9))
    (.mul (.lit (2723217408)) (.atom 12)))
    (.mul (.atom 13) (.mul (.lit (-23887872)) (.atom 13)))))))
    (.mul (.atom 10) (.mul (.atom 14) (.add (.add (.add (.mul (.lit (30576476160)) (.atom 9))
    (.mul (.lit (4586471424)) (powHW1j (.atom 10) 2)))
    (.mul (.atom 12) (.lit (-10701766656))))
    (.mul (.atom 13) (.add (.mul (.lit (-2484338688)) (.atom 10))
    (.mul (.lit (429981696)) (.atom 13))))))))))))


theorem checkGridY : testedBG tenySol gridY0 gridY1 gridY2 2=true := by decide +kernel
noncomputable def shapeY : Form65 :=
    (.add (.mul (.lit (32)) (.mul (powHW1j (.atom 9) 2) (.atom 10)))
    (.add (.mul (.lit (-8)) (.atom 9))
    (.lit (-1))))


noncomputable def diffY : Form65 :=
  subHW1j (reducedBG gridY0 gridY1 gridY2) (.mul sizeBG (.mul (.lit 139968) shapeY))
theorem checkJetY : zeroCheck (QuadBG.cut diffY).a.code=true ∧
    zeroCheck (QuadBG.cut diffY).b.code=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
