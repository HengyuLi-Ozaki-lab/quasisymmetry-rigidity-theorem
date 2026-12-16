import LiftBJ
import LowGBJ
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
noncomputable def bodyG : Form65 :=
    (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (-1152)) (.atom 10))
    (.add (.mul (.lit (-6912)) (.atom 12))
    (.mul (.lit (-1152)) (.atom 11))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.mul (.atom 0) (.mul (powHW1j (.atom 2) 2) (.mul (.atom 9) (.mul (.atom 13) (.add (.mul (.lit (884736)) (.mul (.atom 10) (.atom 18)))
    (.lit (884736)))))))
    (.mul (.atom 14) (.add (.mul (.atom 0) (.add (.add (.mul (.lit (-768)) (.atom 11))
    (.add (.mul (.lit (-138240)) (.mul (.atom 1) (.atom 9)))
    (.mul (.lit (6912)) (.atom 12))))
    (.mul (.atom 10) (.add (.lit (-1920))
    (.mul (.atom 18) (.add (.add (.mul (.lit (-138240)) (.mul (.atom 1) (.atom 9)))
    (.add (.mul (.lit (6912)) (.atom 12))
    (.mul (.lit (-1920)) (.atom 11))))
    (.mul (.atom 10) (.add (.lit (-5376))
    (.mul (.lit (-2304)) (.mul (.atom 10) (.atom 18)))))))))))
    (.mul (.atom 14) (.add (.mul (.atom 0) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 18) (.add (.lit (-4608))
    (.mul (.lit (-4608)) (.mul (.atom 10) (.atom 18))))))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.add (.mul (.lit (768)) (.atom 12))
    (.mul (.atom 9) (.add (.add (.mul (.lit (-184320)) (.atom 1))
    (.mul (.lit (11520)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (55296)) (.atom 4))
    (.mul (.lit (-18432)) (.atom 5)))))))
    (.mul (.atom 18) (.add (.add (.mul (.mul (.lit (18432)) (.atom 9)) (.mul (.atom 12) (.atom 14)))
    (.mul (.atom 11) (.add (.mul (.lit (2304)) (.mul (.atom 9) (.atom 14)))
    (.add (.mul (.lit (1536)) (.atom 12))
    (.mul (.lit (-768)) (.atom 11))))))
    (.mul (.atom 10) (.add (.add (.add (.mul (.lit (5376)) (.atom 12))
    (.mul (.lit (-2688)) (.atom 11)))
    (.mul (.atom 10) (.add (.lit (-2304))
    (.mul (.atom 18) (.add (.add (.mul (.lit (3072)) (.atom 12))
    (.mul (.lit (-1536)) (.atom 11)))
    (.mul (.atom 10) (.add (.mul (.lit (-768)) (.mul (.atom 10) (.atom 18)))
    (.lit (-2688)))))))))
    (.mul (.atom 9) (.add (.add (.add (.mul (.lit (-248832)) (.atom 1))
    (.mul (.lit (14592)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (36864)) (.atom 4))
    (.mul (.lit (-18432)) (.atom 5)))))
    (.mul (.atom 18) (.add (.mul (.atom 14) (.add (.mul (.lit (18432)) (.atom 12))
    (.mul (.lit (2304)) (.atom 11))))
    (.mul (.atom 10) (.add (.add (.mul (.lit (-18432)) (.mul (.atom 0) (.atom 4)))
    (.mul (.lit (-64512)) (.atom 1)))
    (.mul (.atom 14) (.add (.lit (-19968))
    (.mul (.lit (-23040)) (.mul (.atom 10) (.atom 18))))))))))))))))))))))))))))

noncomputable def formulaG : Form65 :=
    (subHW1j (mapForm liftII shortG) (.mul (.atom 18) (.mul (powHW1j (.atom 13) 2) bodyG)))


end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
