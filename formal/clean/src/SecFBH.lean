import PointBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}



noncomputable def fixF : Form65 :=
  (.mul (powHW1j (.atom 9) 5) (.mul (powHW1j (.atom 14) 5) (.add (.add (.lit (26898176))
    (.add (.mul (.lit (-308531968)) (.atom 12))
    (.mul (.lit (-308531968)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (3101369472))
    (.add (.mul (.lit (-6352113664)) (.atom 12))
    (.mul (.lit (-6352113664)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (19301136128))
    (.add (.mul (.lit (-29975907392)) (.atom 12))
    (.mul (.lit (-29975907392)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (43768458432))
    (.add (.mul (.lit (-66140624768)) (.atom 12))
    (.mul (.lit (-66140624768)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (50737646272))
    (.add (.mul (.lit (-86162889216)) (.atom 12))
    (.mul (.lit (-86162889216)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (31850899392))
    (.add (.mul (.lit (-73088295680)) (.atom 12))
    (.mul (.lit (-73088295680)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (7065125696))
    (.add (.mul (.lit (-41460172416)) (.atom 12))
    (.mul (.lit (-41460172416)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-4730866816))
    (.add (.mul (.lit (-15366098816)) (.atom 12))
    (.mul (.lit (-15366098816)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-4380322048))
    (.add (.mul (.lit (-3461889536)) (.atom 12))
    (.mul (.lit (-3461889536)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-1466323712))
    (.add (.mul (.lit (-405135360)) (.atom 12))
    (.mul (.lit (-405135360)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-214572544))
    (.mul (.lit (-9422336)) (.mul (.atom 9) (.atom 14))))
    (.add (.mul (.lit (-16084992)) (.atom 12))
    (.mul (.lit (-16084992)) (.atom 10))))))))))))))))))))))))))))))))))))

theorem orderF : check dblBB 9 0 9 fixF=true := by decide +kernel



noncomputable def certF : Form65 :=
  (.add (.mul (powHW1j (.atom 10) 5) (.add (.mul (.lit (-736)) (.atom 10))
    (.lit (3552))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (powHW1j (.atom 10) 3) (.add (.lit (16704))
    (.mul (.atom 10) (.add (.lit (-115520))
    (.mul (.atom 10) (.add (.mul (.lit (-6624)) (.atom 10))
    (.lit (36944))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.atom 10) (.add (.lit (-343296))
    (.mul (.atom 10) (.add (.lit (391296))
    (.mul (.atom 10) (.add (.lit (1037248))
    (.mul (.atom 10) (.add (.lit (-1313808))
    (.mul (.atom 10) (.add (.mul (.lit (-25760)) (.atom 10))
    (.lit (186768))))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (419328))
    (.mul (.atom 10) (.add (.lit (-5755776))
    (.mul (.atom 10) (.add (.lit (5732672))
    (.mul (.atom 10) (.add (.lit (8759456))
    (.mul (.atom 10) (.add (.lit (-4780768))
    (.mul (.atom 10) (.add (.mul (.lit (-56672)) (.atom 10))
    (.lit (449280)))))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (19132352))
    (.mul (.atom 10) (.add (.lit (-116182880))
    (.mul (.atom 10) (.add (.lit (49576144))
    (.mul (.atom 10) (.add (.lit (26101824))
    (.mul (.atom 10) (.add (.lit (-8373328))
    (.mul (.atom 10) (.add (.mul (.lit (-77280)) (.atom 10))
    (.lit (475840)))))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (982398528))
    (.mul (.atom 10) (.add (.lit (-975518496))
    (.mul (.atom 10) (.add (.lit (195116944))
    (.mul (.atom 10) (.add (.lit (45860256))
    (.mul (.atom 10) (.add (.lit (-8216368))
    (.mul (.atom 10) (.add (.mul (.lit (-66976)) (.atom 10))
    (.lit (38352)))))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (6819507168))
    (.mul (.atom 10) (.add (.lit (-3262981312))
    (.mul (.atom 10) (.add (.lit (370381104))
    (.mul (.atom 10) (.add (.lit (62837888))
    (.mul (.atom 10) (.add (.lit (-4924736))
    (.mul (.atom 10) (.add (.lit (-385776))
    (.mul (.lit (-36064)) (.atom 10)))))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (19035726368))
    (.mul (.atom 10) (.add (.lit (-5738840832))
    (.mul (.atom 10) (.add (.lit (385911632))
    (.mul (.atom 10) (.add (.lit (68356128))
    (.mul (.atom 10) (.add (.lit (-1821616))
    (.mul (.atom 10) (.add (.lit (-352672))
    (.mul (.lit (-11040)) (.atom 10)))))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (29178616608))
    (.mul (.atom 10) (.add (.lit (-6167683200))
    (.mul (.atom 10) (.add (.lit (227567520))
    (.mul (.atom 10) (.add (.lit (50650784))
    (.mul (.atom 10) (.add (.lit (-248416))
    (.mul (.atom 10) (.add (.lit (-121920))
    (.mul (.lit (-1472)) (.atom 10)))))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (28124958880))
    (.mul (.atom 10) (.add (.lit (-4282993600))
    (.mul (.atom 10) (.add (.lit (62876544))
    (.mul (.atom 10) (.add (.lit (21988992))
    (.mul (.atom 10) (.add (.mul (.lit (-13440)) (.atom 10))
    (.lit (105536)))))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (17814985536))
    (.mul (.atom 10) (.add (.lit (-1883868096))
    (.mul (.atom 10) (.add (.lit (-2611136))
    (.mul (.atom 10) (.add (.mul (.lit (31552)) (.atom 10))
    (.lit (4688640)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (7278834432))
    (.mul (.atom 10) (.add (.lit (-481879808))
    (.mul (.atom 10) (.add (.lit (-5335936))
    (.mul (.lit (334848)) (.atom 10)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1781524096))
    (.mul (.atom 10) (.add (.lit (-59062272))
    (.mul (.lit (-766336)) (.atom 10)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (8883456)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (221624064))
    (.mul (.lit (-1873920)) (.atom 10)))))))))))))))))))))))))))))))))))))))))))

theorem okF : vanishes (subHW1j ZeroBE.f fixF) certF=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
