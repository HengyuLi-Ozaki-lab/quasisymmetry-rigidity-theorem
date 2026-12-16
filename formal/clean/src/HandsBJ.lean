import ExactBJ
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
noncomputable def detBJ : Form65 :=
    (.mul (.mul (.lit (16660290337549521518592)) (.mul (.atom 0) (.atom 1))) (.mul (powHW1j (.atom 2) 21) (.mul (powHW1j (.atom 9) 3) (powHW1j (.atom 14) 23))))

noncomputable def handG : Form65 :=
    (.add (.add (.mul (.mul (.lit (-1152)) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.atom 10))
    (.mul (.mul (.lit (-1152)) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.atom 11)))
    (.add (.mul (.mul (.lit (-6912)) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.atom 12))
    (.mul (.mul (powHW1j (.atom 2) 4) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (884736)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (6912)) (.atom 14))
    (.mul (.lit (-46080)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-18432)) (.atom 5))
    (.mul (.lit (55296)) (.atom 4)))))))))) (.atom 18))))

noncomputable def handB : Form65 :=
    (.add (.add (.mul (.mul (.lit (-1024)) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 4))) (.atom 10))
    (.mul (.mul (.lit (-256)) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 4))) (.atom 11)))
    (.add (.mul (.lit (0)) (.atom 12))
    (.mul (.mul (powHW1j (.atom 2) 6) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 6) (.add (.add (.mul (.lit (-3072)) (.atom 14))
    (.mul (.lit (-10240)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-24576)) (.atom 4))
    (.mul (.lit (8192)) (.atom 5)))))))) (.atom 18))))

noncomputable def handC : Form65 :=
    (.add (.add (.mul (.mul (powHW1j (.atom 2) 6) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (-764411904)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (-20570112)) (.atom 14))
    (.mul (.lit (19906560)) (.atom 1)))))))) (.atom 10))
    (.mul (.mul (powHW1j (.atom 2) 6) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (-764411904)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (-11722752)) (.atom 14))
    (.mul (.lit (19906560)) (.atom 1)))))))) (.atom 11)))
    (.add (.mul (.mul (powHW1j (.atom 2) 6) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (-4586471424)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (-34725888)) (.atom 14))
    (.mul (.lit (119439360)) (.atom 1)))))))) (.atom 12))
    (.mul (.mul (powHW1j (.atom 2) 8) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (-587068342272)) (powHW1j (.atom 2) 2))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 2) (.add (.mul (.lit (-36691771392)) (.atom 4))
    (.add (.mul (.lit (12230590464)) (.atom 5))
    (.mul (.lit (-45864714240)) (.mul (.atom 0) (.atom 1))))))
    (.mul (.atom 14) (.add (.mul (.lit (9031385088)) (.mul (.atom 0) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.atom 1) (.add (.mul (.lit (796262400)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-955514880)) (.atom 4))
    (.mul (.lit (318504960)) (.atom 5))))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (17252352)) (.atom 14))
    (.mul (.lit (-389283840)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-46006272)) (.atom 5))
    (.mul (.lit (138018816)) (.atom 4)))))))))))))))) (.atom 18))))

noncomputable def handF : Form65 :=
    (.add (.add (.mul (.mul (powHW1j (.atom 2) 7) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 5) (.add (.mul (.lit (2866544640)) (.atom 2))
    (.mul (.atom 0) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (987955200)) (.atom 14))
    (.mul (.lit (-264093696)) (.atom 1))))))))) (.atom 10))
    (.mul (.mul (powHW1j (.atom 2) 7) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 5) (.add (.mul (.lit (2866544640)) (.atom 2))
    (.mul (.atom 0) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (543375360)) (.atom 14))
    (.mul (.lit (-546766848)) (.atom 1))))))))) (.atom 11)))
    (.add (.mul (.mul (powHW1j (.atom 2) 7) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 5) (.add (.mul (.lit (17199267840)) (.atom 2))
    (.mul (.atom 0) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (1475297280)) (.atom 14))
    (.mul (.lit (-3845947392)) (.atom 1))))))))) (.atom 12))
    (.mul (.mul (powHW1j (.atom 2) 9) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 5) (.add (.mul (.lit (-2201506283520)) (.mul (.atom 0) (powHW1j (.atom 2) 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 2) (.add (.mul (.lit (-377619480576)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-137594142720)) (.atom 4))
    (.mul (.lit (45864714240)) (.atom 5))))))
    (.mul (.atom 14) (.add (.mul (.lit (171638784000)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.atom 1) (.add (.mul (.lit (-39813120000)) (.atom 4))
    (.add (.mul (.lit (-21870673920)) (.mul (.atom 0) (.atom 1)))
    (.mul (.lit (13271040000)) (.atom 5)))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-1580728320)) (.atom 5))
    (.mul (.lit (4742184960)) (.atom 4)))
    (.mul (.atom 0) (.add (.mul (.lit (-592773120)) (.atom 14))
    (.mul (.lit (15707308032)) (.atom 1)))))))))))))))) (.atom 18))))


end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
