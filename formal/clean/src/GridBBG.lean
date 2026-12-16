import ChartBG
import RowBBG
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
noncomputable def gridB0 : Form65 :=
    (.mul (.atom 2) (.mul (powHW1j (.atom 14) 3) (.add (.add (.add (.mul (.lit (22932357120)) (.mul (.atom 9) (.atom 12)))
    (.mul (.lit (-2866544640)) (powHW1j (.atom 12) 2)))
    (.mul (.atom 10) (.add (.mul (.lit (-24461180928)) (.mul (.atom 9) (.atom 10)))
    (.mul (.lit (3057647616)) (.mul (.atom 10) (.atom 12))))))
    (.mul (.atom 13) (.add (.mul (.atom 10) (.add (.add (.mul (.lit (7644119040)) (.atom 9))
    (.mul (.lit (382205952)) (powHW1j (.atom 10) 2)))
    (.mul (.atom 12) (.lit (-1146617856)))))
    (.mul (.atom 13) (.add (.add (.mul (.lit (-382205952)) (.atom 9))
    (.mul (.lit (71663616)) (.atom 12)))
    (.mul (.atom 10) (.add (.mul (.lit (-143327232)) (.atom 10))
    (.mul (.lit (11943936)) (.atom 13)))))))))))

noncomputable def gridB1 : Form65 :=
    (.mul (.atom 2) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 14) (.add (.mul (.atom 10) (.mul (.atom 13) (.add (.mul (.lit (-955514880)) (powHW1j (.atom 10) 3))
    (.mul (.atom 13) (.add (.mul (.lit (549421056)) (powHW1j (.atom 10) 2))
    (.mul (.atom 13) (.add (.mul (.lit (-101523456)) (.atom 10))
    (.mul (.lit (5971968)) (.atom 13)))))))))
    (.mul (.atom 12) (.add (.add (.mul (.lit (-6115295232)) (powHW1j (.atom 10) 3))
    (.mul (.lit (8886288384)) (.mul (.atom 10) (.atom 12))))
    (.mul (.atom 13) (.add (.add (.mul (.lit (4299816960)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-1576599552)) (.atom 12)))
    (.mul (.atom 13) (.add (.mul (.lit (-788299776)) (.atom 10))
    (.mul (.lit (35831808)) (.atom 13))))))))))
    (.mul (.atom 9) (.add (.mul (.atom 13) (.add (.mul (.atom 1) (.add (.add (.mul (.lit (229323571200)) (.atom 9))
    (.mul (.lit (-57330892800)) (.atom 12)))
    (.mul (.atom 13) (.mul (.lit (716636160)) (.atom 13)))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-68797071360)) (.atom 9))
    (.mul (.lit (22932357120)) (.atom 12)))
    (.mul (.atom 13) (.mul (.lit (-262766592)) (.atom 13)))))))
    (.mul (.atom 10) (.add (.mul (.atom 14) (.add (.add (.mul (.lit (183458856960)) (.atom 9))
    (.mul (.lit (61152952320)) (powHW1j (.atom 10) 2)))
    (.mul (.atom 12) (.lit (-105488842752)))))
    (.mul (.atom 13) (.add (.add (.mul (.lit (30576476160)) (.mul (.atom 1) (.atom 10)))
    (.mul (.lit (-11466178560)) (.mul (.atom 1) (.atom 13))))
    (.mul (.atom 14) (.add (.mul (.lit (-32869711872)) (.atom 10))
    (.mul (.lit (5541986304)) (.atom 13)))))))))))))

noncomputable def gridB2 : Form65 :=
    (.mul (.atom 2) (.add (.add (.mul (.atom 9) (.add (.mul (.atom 14) (.add (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (158997676032)) (powHW1j (.atom 9) 2))
    (.mul (.atom 13) (.add (.mul (.lit (-32965263360)) (.mul (.atom 9) (.atom 13)))
    (.mul (.lit (-75644928)) (powHW1j (.atom 13) 3))))))
    (.mul (.atom 1) (.mul (powHW1j (.atom 13) 2) (.add (.mul (.lit (-286654464000)) (.mul (.atom 1) (.atom 9)))
    (.mul (.atom 14) (.add (.mul (.lit (181930033152)) (.atom 9))
    (.mul (.lit (280682496)) (powHW1j (.atom 13) 2)))))))))
    (.mul (.atom 0) (.mul (powHW1j (.atom 13) 2) (.add (.mul (.atom 9) (.add (.mul (.lit (183458856960)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.lit (32105299968)) (.mul (.atom 4) (.atom 14)))
    (.mul (.lit (-8408530944)) (.mul (.atom 5) (.atom 14)))))))
    (.mul (.atom 13) (.mul (.atom 13) (.add (.mul (.lit (573308928)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.lit (47775744)) (.mul (.atom 4) (.atom 14)))
    (.mul (.lit (-11943936)) (.mul (.atom 5) (.atom 14)))))))))))))
    (.mul (.atom 12) (.add (.mul (powHW1j (.atom 14) 3) (.add (.mul (.lit (-12230590464)) (powHW1j (.atom 9) 2))
    (.mul (.atom 12) (.add (.mul (.lit (-37647286272)) (.atom 9))
    (.mul (.lit (4275929088)) (.atom 12))))))
    (.mul (.atom 13) (.mul (.atom 13) (.add (.add (.mul (.lit (-641986560)) (.mul (.atom 12) (powHW1j (.atom 14) 3)))
    (.mul (.lit (8584704)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 3))))
    (.mul (.atom 9) (.add (.add (.mul (.lit (-24031199232)) (.mul (.atom 1) (powHW1j (.atom 14) 2)))
    (.mul (.lit (9164980224)) (powHW1j (.atom 14) 3)))
    (.mul (.atom 0) (.add (.mul (.lit (-45864714240)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.lit (-5064228864)) (.mul (.atom 4) (.atom 14)))
    (.mul (.lit (1337720832)) (.mul (.atom 5) (.atom 14)))))))))))))))
    (.mul (.atom 10) (.add (.mul (.atom 13) (.add (.mul (powHW1j (.atom 14) 2) (.add (.mul (powHW1j (.atom 9) 2) (.add (.add (.mul (.lit (-27518828544)) (.mul (.atom 0) (.atom 4)))
    (.mul (.lit (-920351932416)) (.atom 1)))
    (.mul (.atom 14) (.lit (273914265600)))))
    (.mul (.atom 12) (.add (.add (.mul (.mul (.lit (3822059520)) (.atom 0)) (.mul (.atom 4) (.atom 9)))
    (.mul (.lit (172757090304)) (.mul (.atom 1) (.atom 9))))
    (.mul (.atom 14) (.add (.mul (.lit (-98481733632)) (.atom 9))
    (.mul (.lit (7942717440)) (.atom 12))))))))
    (.mul (.atom 13) (.mul (.atom 13) (.add (.add (.mul (.lit (-317011968)) (.mul (.atom 12) (powHW1j (.atom 14) 3)))
    (.mul (.lit (1430784)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 3))))
    (.mul (.atom 9) (.add (.add (.mul (.lit (-6545276928)) (.mul (.atom 1) (powHW1j (.atom 14) 2)))
    (.mul (.lit (2323095552)) (powHW1j (.atom 14) 3)))
    (.mul (.atom 0) (.add (.mul (.lit (-9172942848)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.lit (-955514880)) (.mul (.atom 4) (.atom 14)))
    (.mul (.lit (238878720)) (.mul (.atom 5) (.atom 14))))))))))))))
    (.mul (.atom 10) (.add (.add (.mul (powHW1j (.atom 14) 3) (.add (.mul (.lit (-492281266176)) (powHW1j (.atom 9) 2))
    (.mul (.atom 12) (.add (.mul (.lit (244102201344)) (.atom 9))
    (.mul (.lit (-19333251072)) (.atom 12))))))
    (.mul (.atom 13) (.mul (.atom 13) (.add (.add (.mul (.lit (3107414016)) (.mul (.atom 12) (powHW1j (.atom 14) 3)))
    (.mul (.lit (-37822464)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 3))))
    (.mul (.atom 9) (.add (.add (.mul (.lit (42042654720)) (.mul (.atom 1) (powHW1j (.atom 14) 2)))
    (.mul (.lit (-21520318464)) (powHW1j (.atom 14) 3)))
    (.mul (.atom 0) (.add (.mul (.lit (24461180928)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.lit (2675441664)) (.mul (.atom 4) (.atom 14)))
    (.mul (.lit (-573308928)) (.mul (.atom 5) (.atom 14)))))))))))))
    (.mul (.atom 10) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 13) (.add (.add (.mul (.mul (.lit (-764411904)) (.atom 0)) (.mul (.atom 4) (.atom 9)))
    (.mul (.lit (-73765748736)) (.mul (.atom 1) (.atom 9))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (78840594432)) (.atom 9))
    (.mul (.lit (-10271784960)) (.atom 12)))
    (.mul (.atom 13) (.mul (.lit (352014336)) (.atom 13)))))))
    (.mul (.atom 10) (.mul (.atom 14) (.add (.add (.add (.mul (.lit (-102261325824)) (.atom 9))
    (.mul (.lit (509607936)) (powHW1j (.atom 10) 2)))
    (.mul (.atom 12) (.lit (9088008192))))
    (.mul (.atom 13) (.add (.mul (.lit (1677459456)) (.atom 10))
    (.mul (.lit (-1345683456)) (.atom 13))))))))))))))))

theorem checkGridB : testedBG tenB gridB0 gridB1 gridB2 4=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
