import FixBJ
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
noncomputable def fullG : Form65 :=
    ZeroBE.g

noncomputable def shortG : Form65 :=
    (.add (.add (.add (.add (.mul (.mul (.lit (-221184)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (powHW1j (.atom 13) 2))))
    (.mul (.lit (1728)) (.atom 12)))
    (.mul (.atom 11) (.add (.lit (288))
    (.add (.mul (.lit (96)) (.atom 12))
    (.mul (.lit (-48)) (.atom 11))))))
    (.mul (.atom 10) (.add (.add (.mul (.lit (-864)) (.atom 12))
    (.mul (.lit (240)) (.atom 11)))
    (.mul (.atom 10) (.add (.add (.mul (.lit (192)) (.atom 12))
    (.mul (.lit (-96)) (.atom 11)))
    (.mul (.atom 10) (.add (.lit (288))
    (.mul (.lit (-48)) (.atom 10)))))))))
    (.mul (.atom 14) (.add (.mul (.atom 9) (.add (.add (.mul (.lit (1152)) (.atom 12))
    (.mul (.lit (144)) (.atom 11)))
    (.mul (.atom 10) (.add (.lit (576))
    (.mul (.lit (-1440)) (.atom 10))))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.add (.mul (.mul (.lit (2304)) (.atom 4)) (.mul (.atom 9) (.atom 10)))
    (.mul (.atom 2) (.mul (.atom 13) (.mul (.atom 14) (.add (.add (.mul (.lit (96)) (.atom 11))
    (.mul (.lit (96)) (powHW1j (.atom 10) 2)))
    (.mul (.atom 9) (.add (.mul (.lit (29952)) (.atom 1))
    (.mul (.lit (3072)) (.atom 14)))))))))
    (.mul (.atom 0) (.add (.add (.mul (.lit (-288)) (.atom 11))
    (.mul (.atom 9) (.add (.mul (.lit (34560)) (.atom 1))
    (.mul (.atom 14) (.add (.lit (-1152))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.mul (.lit (-18432)) (.atom 4))
    (.mul (.lit (4608)) (.atom 5))))))))))
    (.mul (.atom 10) (.add (.add (.add (.lit (576))
    (.add (.mul (.lit (48)) (.atom 11))
    (.mul (.lit (-96)) (.atom 12))))
    (.mul (.atom 9) (.add (.mul (.lit (-8064)) (.atom 1))
    (.mul (.lit (6144)) (.atom 14)))))
    (.mul (.atom 10) (.add (.lit (-384))
    (.mul (.lit (48)) (.atom 10))))))))))))))

noncomputable def tailG : Form65 :=
    (subHW1j fullG shortG)


end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
