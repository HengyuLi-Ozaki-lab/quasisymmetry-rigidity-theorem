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



noncomputable def fixB : Form65 :=
  (.mul (powHW1j (.atom 9) 5) (.mul (powHW1j (.atom 14) 5) (.add (.add (.lit (-189952))
    (.add (.mul (.lit (816608)) (.atom 12))
    (.mul (.lit (816608)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-4456512))
    (.add (.mul (.lit (7166736)) (.atom 12))
    (.mul (.lit (7166736)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-12216992))
    (.add (.mul (.lit (17344432)) (.atom 12))
    (.mul (.lit (17344432)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-10805280))
    (.add (.mul (.lit (18778144)) (.atom 12))
    (.mul (.lit (18778144)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-1876896))
    (.add (.mul (.lit (10374656)) (.atom 12))
    (.mul (.lit (10374656)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (2242208))
    (.add (.mul (.lit (2864096)) (.atom 12))
    (.mul (.lit (2864096)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.mul (.lit (182784)) (.mul (.atom 9) (.atom 14)))
    (.lit (1234816)))
    (.add (.mul (.lit (312256)) (.atom 12))
    (.mul (.lit (312256)) (.atom 10))))))))))))))))))))))))

theorem orderB : check dblBB 9 0 9 fixB=true := by decide +kernel

theorem orderDB : check dblBB 9 0 9 (D6 fixB)=true := by decide +kernel



noncomputable def certB : Form65 :=
  (.add (.mul (.lit (80)) (powHW1j (.atom 10) 3))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.atom 10) (.add (.lit (768))
    (.mul (.atom 10) (.add (.lit (-640))
    (.mul (.lit (648)) (.atom 10))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (3456))
    (.mul (.atom 10) (.add (.lit (-544))
    (.mul (.atom 10) (.add (.lit (-3616))
    (.mul (.lit (1632)) (.atom 10)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (15552))
    (.mul (.atom 10) (.add (.lit (-6160))
    (.mul (.atom 10) (.add (.lit (-4672))
    (.mul (.lit (296)) (.atom 10)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-21056))
    (.mul (.atom 10) (.add (.lit (85576))
    (.mul (.atom 10) (.add (.mul (.lit (-4184)) (.atom 10))
    (.lit (-4096)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-1258368))
    (.mul (.atom 10) (.add (.lit (482568))
    (.mul (.atom 10) (.add (.mul (.lit (-5856)) (.atom 10))
    (.lit (-1560)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-4440736))
    (.mul (.atom 10) (.add (.lit (834192))
    (.mul (.atom 10) (.add (.mul (.lit (-2808)) (.atom 10))
    (.lit (6456)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-6074128))
    (.mul (.atom 10) (.add (.lit (633760))
    (.mul (.atom 10) (.add (.mul (.lit (-368)) (.atom 10))
    (.lit (7376)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-3978480))
    (.mul (.atom 10) (.add (.mul (.lit (1760)) (.atom 10))
    (.lit (218416)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-1251232))
    (.add (.mul (.lit (-150720)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (27616)) (.atom 10)))))))))))))))))))))))))))))))

theorem okB : vanishes (subHW1j ZeroBE.b fixB) certB=true := by decide +kernel



noncomputable def certDB : Form65 :=
  (.add (.mul (.lit (800)) (powHW1j (.atom 10) 3))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.atom 10) (.add (.lit (7680))
    (.mul (.atom 10) (.add (.lit (-7040))
    (.mul (.atom 10) (.add (.mul (.lit (-112)) (.atom 10))
    (.lit (15600))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (42240))
    (.mul (.atom 10) (.add (.lit (2496))
    (.mul (.atom 10) (.add (.lit (-106080))
    (.mul (.atom 10) (.add (.mul (.lit (712)) (.atom 10))
    (.lit (88528)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (446976))
    (.mul (.atom 10) (.add (.lit (-244384))
    (.mul (.atom 10) (.add (.lit (-400432))
    (.mul (.atom 10) (.add (.mul (.lit (8240)) (.atom 10))
    (.lit (163392)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (824064))
    (.mul (.atom 10) (.add (.lit (1638192))
    (.mul (.atom 10) (.add (.lit (-1125456))
    (.mul (.atom 10) (.add (.lit (-47928))
    (.mul (.lit (23240)) (.atom 10)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-29154176))
    (.mul (.atom 10) (.add (.lit (25329136))
    (.mul (.atom 10) (.add (.lit (-2903344))
    (.mul (.atom 10) (.add (.lit (-592040))
    (.mul (.lit (29816)) (.atom 10)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-166980560))
    (.mul (.atom 10) (.add (.lit (88257104))
    (.mul (.atom 10) (.add (.lit (-4330096))
    (.mul (.atom 10) (.add (.lit (-881408))
    (.mul (.lit (19376)) (.atom 10)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-382862816))
    (.mul (.atom 10) (.add (.lit (140953408))
    (.mul (.atom 10) (.add (.lit (-3165840))
    (.mul (.atom 10) (.add (.lit (-587696))
    (.mul (.lit (6120)) (.atom 10)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-471512688))
    (.mul (.atom 10) (.add (.lit (120667952))
    (.mul (.atom 10) (.add (.lit (-983184))
    (.mul (.atom 10) (.add (.lit (-180448))
    (.mul (.lit (736)) (.atom 10)))))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-338759616))
    (.mul (.atom 10) (.add (.lit (57155808))
    (.mul (.atom 10) (.add (.lit (-51152))
    (.mul (.lit (-19712)) (.atom 10)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-142116960))
    (.mul (.atom 10) (.add (.mul (.lit (18688)) (.atom 10))
    (.lit (14092096)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-32219744))
    (.add (.mul (.lit (-3040704)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (1406976)) (.atom 10)))))))))))))))))))))))))))))))))))))

theorem okDB : vanishes (subHW1j (D6 ZeroBE.b) (D6 fixB)) certDB=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
