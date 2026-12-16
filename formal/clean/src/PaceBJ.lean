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
noncomputable def paceX : Form65 :=
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (4))
    (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 13) (.mul (.atom 14) (.add (.mul (.mul (.lit (-64)) (.atom 9)) (.mul (.atom 14) (.atom 18)))
    (.lit (-16))))))))))

noncomputable def paceY : Form65 :=
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-16))
    (.mul (.atom 14) (.add (.mul (.mul (.lit (32)) (.atom 0)) (.mul (.atom 2) (.atom 13)))
    (.mul (.atom 9) (.mul (.atom 18) (.add (.lit (-48))
    (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 13) (.mul (.atom 14) (.add (.lit (448))
    (.mul (.mul (.lit (1280)) (.atom 9)) (.mul (.atom 14) (.atom 18))))))))))))))))

noncomputable def paceZ : Form65 :=
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (2))
    (.mul (.mul (.lit (-20)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 2) (.atom 13)))))
    (.mul (.atom 9) (.mul (.atom 14) (.mul (.atom 18) (.add (.lit (8))
    (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 13) (.add (.mul (.lit (-80)) (.atom 1))
    (.mul (.atom 14) (.add (.mul (.mul (.lit (-160)) (.atom 9)) (.mul (.atom 14) (.atom 18)))
    (.lit (-40)))))))))))))))


noncomputable def pace (j : ℕ) : Form65 :=
  if j=10 then paceX else if j=11 then paceY else if j=12 then paceZ else .atom j
noncomputable def kickG : Form65 :=
    (.mul (powHW1j (.atom 2) 4) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (884736)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (-46080)) (.atom 1))
    (.mul (.lit (6912)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (55296)) (.atom 4))
    (.mul (.lit (-18432)) (.atom 5))))))))))

noncomputable def kickB : Form65 :=
    (.mul (powHW1j (.atom 2) 6) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 6) (.add (.add (.mul (.lit (-10240)) (.atom 1))
    (.mul (.lit (-3072)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (-24576)) (.atom 4))
    (.mul (.lit (8192)) (.atom 5))))))))

noncomputable def kickC : Form65 :=
    (.mul (powHW1j (.atom 2) 8) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (-587068342272)) (powHW1j (.atom 2) 2))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 2) (.add (.mul (.lit (-45864714240)) (.mul (.atom 0) (.atom 1)))
    (.add (.mul (.lit (-36691771392)) (.atom 4))
    (.mul (.lit (12230590464)) (.atom 5)))))
    (.mul (.atom 14) (.add (.mul (.lit (9031385088)) (.mul (.atom 0) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.atom 14) (.add (.mul (.lit (17252352)) (.atom 14))
    (.mul (.atom 0) (.add (.mul (.lit (138018816)) (.atom 4))
    (.mul (.lit (-46006272)) (.atom 5))))))
    (.mul (.atom 1) (.add (.add (.mul (.lit (796262400)) (.atom 1))
    (.mul (.lit (-389283840)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (-955514880)) (.atom 4))
    (.mul (.lit (318504960)) (.atom 5))))))))))))))))

noncomputable def kickF : Form65 :=
    (.mul (powHW1j (.atom 2) 9) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 5) (.add (.mul (.lit (-2201506283520)) (.mul (.atom 0) (powHW1j (.atom 2) 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 2) (.add (.mul (.lit (-377619480576)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-137594142720)) (.atom 4))
    (.mul (.lit (45864714240)) (.atom 5))))))
    (.mul (.atom 14) (.add (.mul (.lit (171638784000)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.atom 14) (.add (.mul (.lit (4742184960)) (.atom 4))
    (.add (.mul (.lit (-1580728320)) (.atom 5))
    (.mul (.lit (-592773120)) (.mul (.atom 0) (.atom 14))))))
    (.mul (.atom 1) (.add (.add (.mul (.lit (-39813120000)) (.atom 4))
    (.mul (.lit (13271040000)) (.atom 5)))
    (.mul (.atom 0) (.add (.mul (.lit (-21870673920)) (.atom 1))
    (.mul (.lit (15707308032)) (.atom 14))))))))))))))))


end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
