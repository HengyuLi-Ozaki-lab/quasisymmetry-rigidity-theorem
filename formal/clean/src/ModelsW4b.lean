import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000



noncomputable def pairW4b (a b c : Form65) : Form65 :=
  .add (.mul a coreX140) (.add (.mul b coreV140) c)
noncomputable def hiddenW4b (a b c x v k : Form65) : Form65 :=
  .add (combine140 a b c varU139 varF139 varL139)
    (.mul (.mul (.lit 4) (.atom 13)) (pairW4b x v k))
noncomputable def CuW4b : Form65 :=
  (.lit (1))
noncomputable def CfW4b : Form65 :=
  (.lit (0))
noncomputable def ClW4b : Form65 :=
  (.lit (0))
noncomputable def CxW4b : Form65 :=
  (.mul (.atom 1) (.mul (.atom 1) (.lit (-1))))
noncomputable def CvW4b : Form65 :=
  (.lit (0))
noncomputable def HuW4b : Form65 :=
  (.add (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 1) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (10)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (10)))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (10)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (10)))))))) (.add (.mul (.atom 1) (.lit (9))) (.lit (6))))
noncomputable def HfW4b : Form65 :=
  (.lit (3))
noncomputable def HlW4b : Form65 :=
  (.lit (-3))
noncomputable def HxW4b : Form65 :=
  (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 1) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-10)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-10)))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-10)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-10)))))))) (.add (.mul (.atom 1) (.lit (-6))) (.lit (-3))))))
noncomputable def HvW4b : Form65 :=
  (.mul (.atom 1) (.mul (.atom 1) (.lit (6))))
noncomputable def DuW4b : Form65 :=
  (.add (.mul (.atom 1) (.lit (1))) (.lit (3)))
noncomputable def DfW4b : Form65 :=
  (.lit (1))
noncomputable def DlW4b : Form65 :=
  (.lit (1))
noncomputable def DxW4b : Form65 :=
  (.lit (0))
noncomputable def DvW4b : Form65 :=
  (.lit (0))
noncomputable def QxW4b : Form65 :=
  (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-1))) (.lit (-9)))) (.lit (-9)))))
noncomputable def QvW4b : Form65 :=
  (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-5))) (.lit (-3)))))
noncomputable def RxW4b : Form65 :=
  (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (16))) (.lit (24)))) (.lit (9)))))
noncomputable def RvW4b : Form65 :=
  (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (8))) (.lit (10)))) (.lit (3)))))
noncomputable def freeC0W4b : Form65 :=
  (.add (.mul coreB140 (.lit (0))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (-8))) (.lit (6))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-6))) (.mul (.atom 5) (.lit (2))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-2)))) (.mul (.atom 3) (.mul (.atom 7) (.lit (-12)))))))) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (4))) (.lit (-16))))) (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 4) (.lit (-6))) (.mul (.atom 5) (.lit (2)))))))) (.mul (.atom 3) (.mul (.atom 3) (.mul (.atom 8) (.lit (-8)))))))) (.mul (.atom 0) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-2)))) (.add (.mul (.atom 6) (.lit (8))) (.lit (-11))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 0) (.mul (.atom 7) (.lit (-6)))) (.add (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 3) (.mul (.atom 8) (.lit (4)))))) (.mul (.atom 4) (.mul (.atom 4) (.lit (-1))))))) (.mul (.atom 0) (.mul (.atom 3) (.mul (.atom 8) (.lit (-4)))))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-2)))) (.mul (.atom 11) (.lit (4))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-2)))) (.mul (.atom 11) (.lit (-1)))))))))))
noncomputable def modelC0W4b : Form65 :=
  hiddenW4b CuW4b CfW4b ClW4b CxW4b CvW4b freeC0W4b
noncomputable def remainC0W4b : Form65 :=
  remainW4a
    shiftX0W4a
    shiftV0W4a
    shiftB0W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (4)))) (.mul (.atom 11) (.lit (4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-8)))) (.mul (.atom 11) (.lit (-8)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
noncomputable def testC0W4b : Form65 :=
  cmp138 1 outCW4a modelC0W4b remainC0W4b
noncomputable def freeH0W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (6))) (.lit (-9))))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 1) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-20)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20)))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-40)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-40))))))) (.mul (.atom 11) (.mul (.atom 3) (.add (.mul (.atom 1) (.lit (40))) (.lit (30))))))) (.add (.mul (.atom 10) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-20)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20)))))) (.mul (.atom 11) (.mul (.atom 3) (.lit (-10))))))) (.mul (.atom 9) (.add (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (36))) (.mul (.atom 5) (.lit (-12)))))) (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (-108))) (.mul (.atom 5) (.lit (36))))))))) (.add (.mul (.atom 9) (.add (.mul (.atom 11) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (12)))) (.mul (.atom 11) (.lit (-48))))) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (-108))) (.mul (.atom 5) (.lit (72))))) (.mul (.atom 5) (.mul (.atom 5) (.lit (-12))))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-18))) (.lit (-33)))) (.lit (-15))))))) (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 11) (.mul (.atom 11) (.mul (.atom 11) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (40))) (.lit (30)))) (.lit (-10)))))))))) (.add (.mul (.atom 9) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-18)))) (.add (.mul (.atom 6) (.lit (72))) (.lit (-99))))) (.add (.mul (.atom 11) (.mul (.atom 7) (.lit (-54)))) (.mul (.atom 3) (.mul (.atom 8) (.lit (-36))))))) (.mul (.atom 11) (.mul (.atom 4) (.mul (.atom 4) (.lit (-9))))))) (.mul (.atom 1) (.mul (.atom 11) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (60))) (.lit (54)))) (.lit (-15)))))))))))
noncomputable def modelH0W4b : Form65 :=
  hiddenW4b HuW4b HfW4b HlW4b HxW4b HvW4b freeH0W4b
noncomputable def remainH0W4b : Form65 :=
  remainW4a
    shiftX0W4a
    shiftV0W4a
    shiftB0W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (24)))) (.mul (.atom 11) (.lit (-120)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (-12)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (12)))) (.mul (.atom 11) (.lit (-120)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (72))) (.mul (.atom 5) (.lit (-24))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (12)))) (.mul (.atom 11) (.lit (-96))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (24)))
noncomputable def testH0W4b : Form65 :=
  cmp138 1 outHW4a modelH0W4b remainH0W4b
noncomputable def freeD0W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.lit (1)))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-2)))) (.add (.mul (.atom 6) (.lit (8))) (.lit (6))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (30))) (.mul (.atom 5) (.lit (-10))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-6)))) (.mul (.atom 3) (.mul (.atom 7) (.lit (12)))))))) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-2)))) (.add (.mul (.atom 6) (.lit (-4))) (.lit (16))))) (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 4) (.lit (-18))) (.mul (.atom 5) (.lit (6)))))))) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (36))) (.mul (.atom 5) (.lit (-24))))) (.add (.mul (.atom 3) (.mul (.atom 3) (.mul (.atom 8) (.lit (8))))) (.mul (.atom 5) (.mul (.atom 5) (.lit (4))))))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (4))) (.lit (7)))) (.lit (3)))))) (.mul (.atom 9) (.mul (.atom 11) (.mul (.atom 11) (.mul (.atom 3) (.mul (.atom 8) (.lit (-4))))))))) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 11) (.lit (-4)))))))))))
noncomputable def modelD0W4b : Form65 :=
  hiddenW4b DuW4b DfW4b DlW4b DxW4b DvW4b freeD0W4b
noncomputable def remainD0W4b : Form65 :=
  remainW4a
    shiftX0W4a
    shiftV0W4a
    shiftB0W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-12)))) (.mul (.atom 11) (.lit (-4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (-4)))
    (pert140 (.mul (.atom 10) (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.lit (-4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-24))) (.mul (.atom 5) (.lit (8))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-4)))) (.mul (.atom 11) (.lit (32))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
noncomputable def testD0W4b : Form65 :=
  cmp138 1 outDW4a modelD0W4b remainD0W4b
noncomputable def freeQ0W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-3))) (.lit (-7)))) (.lit (-6))))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 9) (.add (.mul (.atom 0) (.add (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (30))) (.mul (.atom 5) (.lit (-10)))))) (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (-30))) (.mul (.atom 5) (.lit (10))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (10)))) (.mul (.atom 11) (.lit (-6))))) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (36))) (.mul (.atom 5) (.lit (-24))))) (.mul (.atom 5) (.mul (.atom 5) (.lit (4)))))))) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-7))) (.lit (-19)))) (.lit (-21)))) (.lit (-18)))) (.lit (-9))))) (.mul (.atom 0) (.mul (.atom 9) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-4)))) (.add (.mul (.atom 6) (.lit (16))) (.lit (-22)))))))) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.add (.mul (.atom 4) (.lit (12))) (.mul (.atom 5) (.lit (-4))))) (.add (.mul (.atom 4) (.lit (18))) (.mul (.atom 5) (.lit (-6)))))) (.mul (.atom 11) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (8))) (.lit (12)))) (.lit (-3)))))) (.mul (.atom 11) (.lit (-9))))) (.mul (.atom 9) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 7) (.lit (-12)))) (.mul (.atom 3) (.mul (.atom 8) (.lit (-8)))))) (.mul (.atom 11) (.mul (.atom 4) (.mul (.atom 4) (.lit (-2)))))))))))))
noncomputable def modelQ0W4b : Form65 :=
  pairW4b QxW4b QvW4b freeQ0W4b
noncomputable def remainQ0W4b : Form65 :=
  remainW4a
    shiftX0W4a
    shiftV0W4a
    shiftB0W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 11) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (-217728))) (.mul (.atom 5) (.lit (72576))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (41472)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20736))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (-196992))) (.mul (.atom 5) (.lit (41472))))) (.mul (.atom 7) (.lit (10368)))))) (.add (.mul (.atom 0) (.mul (.atom 7) (.add (.mul (.atom 4) (.lit (31104))) (.mul (.atom 5) (.lit (-10368)))))) (.mul (.atom 2) (.mul (.atom 3) (.add (.mul (.atom 4) (.lit (62208))) (.mul (.atom 5) (.lit (-20736))))))))) (.mul (.atom 11) (.mul (.atom 8) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-62208))) (.mul (.atom 5) (.lit (20736))))) (.mul (.atom 11) (.lit (-20736)))))))) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (20736))) (.mul (.atom 5) (.lit (-6912))))) (.mul (.atom 11) (.lit (-6912)))))))) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (20736)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-10368)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (-36288)))) (.mul (.atom 7) (.lit (5184)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-10368)))))) (.mul (.atom 2) (.lit (-17280)))) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (41472)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20736)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (-72576)))) (.mul (.atom 7) (.lit (10368)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-20736)))))) (.mul (.atom 2) (.lit (12096)))) (.mul (.atom 2) (.lit (60480))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 11) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (-217728))) (.mul (.atom 5) (.lit (72576))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (41472)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20736))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (-196992))) (.mul (.atom 5) (.lit (41472))))) (.mul (.atom 7) (.lit (10368)))))) (.add (.mul (.atom 0) (.mul (.atom 7) (.add (.mul (.atom 4) (.lit (31104))) (.mul (.atom 5) (.lit (-10368)))))) (.mul (.atom 2) (.mul (.atom 3) (.add (.mul (.atom 4) (.lit (62208))) (.mul (.atom 5) (.lit (-20736))))))))) (.mul (.atom 11) (.mul (.atom 8) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-62208))) (.mul (.atom 5) (.lit (20736))))) (.mul (.atom 11) (.lit (-20736)))))))) (.mul (.atom 11) (.mul (.atom 2) (.lit (-13824))))))) (.lit (0)) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (20736)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-10368)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (-36288)))) (.mul (.atom 7) (.lit (5184)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-10368)))))) (.mul (.atom 2) (.lit (32832)))) (.mul (.atom 2) (.lit (15552))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-62208))) (.mul (.atom 5) (.lit (20736))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (34560)))) (.mul (.atom 11) (.lit (-27648)))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 2) (.lit (-29952))))
noncomputable def testQ0W4b : Form65 :=
  cmp138 1 jQW4a (.mul jScaleW4a modelQ0W4b) remainQ0W4b
noncomputable def freeR0W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (4))) (.lit (15)))) (.lit (17)))) (.lit (6))))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-24))) (.mul (.atom 5) (.lit (8))))) (.add (.mul (.atom 1) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (12)))) (.mul (.atom 11) (.lit (-16))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (37)))) (.mul (.atom 11) (.lit (-32))))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-42))) (.mul (.atom 5) (.lit (14))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (53)))) (.mul (.atom 11) (.lit (-7))))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-18))) (.mul (.atom 5) (.lit (6))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (52)))) (.mul (.atom 11) (.lit (18))))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (33)))) (.mul (.atom 11) (.lit (9)))))) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 9) (.mul (.atom 11) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (12))) (.mul (.atom 5) (.lit (-4))))) (.mul (.atom 11) (.lit (4)))))) (.lit (9))))))))))
noncomputable def modelR0W4b : Form65 :=
  pairW4b RxW4b RvW4b freeR0W4b
noncomputable def remainR0W4b : Form65 :=
  remainW4a
    shiftX0W4a
    shiftV0W4a
    shiftB0W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 11) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (145152))) (.mul (.atom 5) (.lit (-48384))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-27648)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (13824))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (131328))) (.mul (.atom 5) (.lit (-27648))))) (.mul (.atom 7) (.lit (-6912)))))) (.add (.mul (.atom 0) (.mul (.atom 7) (.add (.mul (.atom 4) (.lit (-20736))) (.mul (.atom 5) (.lit (6912)))))) (.mul (.atom 2) (.mul (.atom 3) (.add (.mul (.atom 4) (.lit (-41472))) (.mul (.atom 5) (.lit (13824))))))))) (.mul (.atom 11) (.mul (.atom 8) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (41472))) (.mul (.atom 5) (.lit (-13824))))) (.mul (.atom 11) (.lit (13824)))))))) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-27648))) (.mul (.atom 5) (.lit (9216))))) (.mul (.atom 11) (.lit (-2304)))))))) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-13824)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (6912)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (24192)))) (.mul (.atom 7) (.lit (-3456)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (6912)))))) (.mul (.atom 2) (.lit (1152)))) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-27648)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (13824)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (48384)))) (.mul (.atom 7) (.lit (-6912)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (13824)))))) (.mul (.atom 2) (.lit (5760)))) (.mul (.atom 2) (.lit (108288))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 11) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (145152))) (.mul (.atom 5) (.lit (-48384))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-27648)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (13824))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (131328))) (.mul (.atom 5) (.lit (-27648))))) (.mul (.atom 7) (.lit (-6912)))))) (.add (.mul (.atom 0) (.mul (.atom 7) (.add (.mul (.atom 4) (.lit (-20736))) (.mul (.atom 5) (.lit (6912)))))) (.mul (.atom 2) (.mul (.atom 3) (.add (.mul (.atom 4) (.lit (-41472))) (.mul (.atom 5) (.lit (13824))))))))) (.mul (.atom 11) (.mul (.atom 8) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (41472))) (.mul (.atom 5) (.lit (-13824))))) (.mul (.atom 11) (.lit (13824)))))))) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-58752))) (.mul (.atom 5) (.lit (19584))))) (.mul (.atom 11) (.lit (-12672)))))))) (.lit (0)) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-13824)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (6912)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (24192)))) (.mul (.atom 7) (.lit (-3456)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (6912)))))) (.mul (.atom 2) (.lit (13248)))) (.mul (.atom 2) (.lit (116928))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-31104))) (.mul (.atom 5) (.lit (10368))))) (.mul (.atom 11) (.lit (3456))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 2) (.lit (4608))))
noncomputable def testR0W4b : Form65 :=
  cmp138 1 jRW4a (.mul jScaleW4a modelR0W4b) remainR0W4b
noncomputable def freeC1W4b : Form65 :=
  (.add (.mul coreB140 (.lit (0))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (-8))) (.lit (10))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (6))) (.mul (.atom 5) (.lit (-2))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (2)))) (.mul (.atom 3) (.mul (.atom 7) (.lit (-12)))))))) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (4))) (.lit (-16))))) (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 4) (.lit (6))) (.mul (.atom 5) (.lit (-2)))))))) (.mul (.atom 3) (.mul (.atom 3) (.mul (.atom 8) (.lit (-8)))))))) (.mul (.atom 0) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-2)))) (.add (.mul (.atom 6) (.lit (8))) (.lit (-11))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 0) (.mul (.atom 7) (.lit (-6)))) (.add (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 3) (.mul (.atom 8) (.lit (4)))))) (.mul (.atom 4) (.mul (.atom 4) (.lit (-1))))))) (.mul (.atom 0) (.mul (.atom 3) (.mul (.atom 8) (.lit (-4)))))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-2)))) (.mul (.atom 11) (.lit (4))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-2)))) (.mul (.atom 11) (.lit (-1)))))))))))
noncomputable def modelC1W4b : Form65 :=
  hiddenW4b CuW4b CfW4b ClW4b CxW4b CvW4b freeC1W4b
noncomputable def remainC1W4b : Form65 :=
  remainW4a
    shiftX1W4a
    shiftV1W4a
    shiftB1W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (4)))) (.mul (.atom 11) (.lit (4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-4)))) (.mul (.atom 11) (.lit (-4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
noncomputable def testC1W4b : Form65 :=
  cmp138 1 outCW4a modelC1W4b remainC1W4b
noncomputable def freeH1W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (6))) (.lit (-9))))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 1) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-20)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20)))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-40)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-40))))))) (.mul (.atom 11) (.mul (.atom 3) (.add (.mul (.atom 1) (.lit (40))) (.lit (30))))))) (.add (.mul (.atom 10) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-20)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20)))))) (.mul (.atom 11) (.mul (.atom 3) (.lit (-10))))))) (.mul (.atom 9) (.add (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (-9))) (.mul (.atom 5) (.lit (3)))))) (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (126))) (.mul (.atom 5) (.lit (-42))))))))) (.add (.mul (.atom 9) (.add (.mul (.atom 11) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-3)))) (.mul (.atom 11) (.lit (36))))) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (-54))) (.mul (.atom 5) (.lit (36))))) (.mul (.atom 5) (.mul (.atom 5) (.lit (-6))))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-18))) (.lit (-33)))) (.lit (-15))))))) (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 11) (.mul (.atom 11) (.mul (.atom 11) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (40))) (.lit (30)))) (.lit (-10)))))))))) (.add (.mul (.atom 9) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-18)))) (.add (.mul (.atom 6) (.lit (72))) (.lit (-99))))) (.add (.mul (.atom 11) (.mul (.atom 7) (.lit (-54)))) (.mul (.atom 3) (.mul (.atom 8) (.lit (-36))))))) (.mul (.atom 11) (.mul (.atom 4) (.mul (.atom 4) (.lit (-9))))))) (.mul (.atom 1) (.mul (.atom 11) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (60))) (.lit (54)))) (.lit (-15)))))))))))
noncomputable def modelH1W4b : Form65 :=
  hiddenW4b HuW4b HfW4b HlW4b HxW4b HvW4b freeH1W4b
noncomputable def remainH1W4b : Form65 :=
  remainW4a
    shiftX1W4a
    shiftV1W4a
    shiftB1W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (24)))) (.mul (.atom 11) (.lit (-120)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (-12)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (12)))) (.mul (.atom 11) (.lit (-120)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-36))) (.mul (.atom 5) (.lit (12))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (6)))) (.mul (.atom 11) (.lit (-72))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (12)))
noncomputable def testH1W4b : Form65 :=
  cmp138 1 outHW4a modelH1W4b remainH1W4b
noncomputable def freeD1W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.lit (1)))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-2)))) (.add (.mul (.atom 6) (.lit (8))) (.lit (-18))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-30))) (.mul (.atom 5) (.lit (10))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (1)))) (.mul (.atom 3) (.mul (.atom 7) (.lit (12)))))))) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-2)))) (.add (.mul (.atom 6) (.lit (-4))) (.lit (16))))) (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 4) (.lit (3))) (.mul (.atom 5) (.lit (-1)))))))) (.mul (.atom 3) (.mul (.atom 3) (.mul (.atom 8) (.lit (8)))))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (4))) (.lit (7)))) (.lit (3)))))) (.mul (.atom 9) (.mul (.atom 11) (.mul (.atom 11) (.mul (.atom 3) (.mul (.atom 8) (.lit (-4))))))))) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 11) (.lit (-4)))))))))))
noncomputable def modelD1W4b : Form65 :=
  hiddenW4b DuW4b DfW4b DlW4b DxW4b DvW4b freeD1W4b
noncomputable def remainD1W4b : Form65 :=
  remainW4a
    shiftX1W4a
    shiftV1W4a
    shiftB1W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-12)))) (.mul (.atom 11) (.lit (-4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (-4)))
    (pert140 (.mul (.atom 10) (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.lit (-4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-2)))) (.mul (.atom 11) (.lit (20)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
noncomputable def testD1W4b : Form65 :=
  cmp138 1 outDW4a modelD1W4b remainD1W4b
noncomputable def freeQ1W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-3))) (.lit (-7)))) (.lit (-6))))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 9) (.add (.mul (.atom 0) (.add (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (-15))) (.mul (.atom 5) (.lit (5)))))) (.mul (.atom 11) (.add (.mul (.atom 4) (.lit (21))) (.mul (.atom 5) (.lit (-7))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-5)))) (.mul (.atom 11) (.lit (4))))) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (-27))) (.mul (.atom 5) (.lit (18))))) (.mul (.atom 5) (.mul (.atom 5) (.lit (-3)))))))) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-7))) (.lit (-19)))) (.lit (-21)))) (.lit (-18)))) (.lit (-9))))) (.mul (.atom 0) (.mul (.atom 9) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-4)))) (.add (.mul (.atom 6) (.lit (16))) (.lit (-22)))))))) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.add (.mul (.atom 4) (.lit (12))) (.mul (.atom 5) (.lit (-4))))) (.add (.mul (.atom 4) (.lit (18))) (.mul (.atom 5) (.lit (-6)))))) (.mul (.atom 11) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (8))) (.lit (12)))) (.lit (-3)))))) (.mul (.atom 11) (.lit (-9))))) (.mul (.atom 9) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 7) (.lit (-12)))) (.mul (.atom 3) (.mul (.atom 8) (.lit (-8)))))) (.mul (.atom 11) (.mul (.atom 4) (.mul (.atom 4) (.lit (-2)))))))))))))
noncomputable def modelQ1W4b : Form65 :=
  pairW4b QxW4b QvW4b freeQ1W4b
noncomputable def remainQ1W4b : Form65 :=
  remainW4a
    shiftX1W4a
    shiftV1W4a
    shiftB1W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (124416))) (.mul (.atom 5) (.lit (-41472))))) (.mul (.atom 11) (.lit (27648))))))) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (20736)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-10368)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (-36288)))) (.mul (.atom 7) (.lit (5184)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-10368)))))) (.mul (.atom 2) (.lit (-17280)))) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (41472)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-20736)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (-72576)))) (.mul (.atom 7) (.lit (10368)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-20736)))))) (.mul (.atom 2) (.lit (12096)))) (.mul (.atom 2) (.lit (60480))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (124416))) (.mul (.atom 5) (.lit (-41472))))) (.mul (.atom 11) (.lit (27648))))))) (.lit (0)) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (20736)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-10368)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (-36288)))) (.mul (.atom 7) (.lit (5184)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-10368)))))) (.mul (.atom 2) (.lit (32832)))) (.mul (.atom 2) (.lit (15552))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-31104))) (.mul (.atom 5) (.lit (10368))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (17280)))) (.mul (.atom 11) (.lit (-13824)))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 2) (.lit (-14976))))
noncomputable def testQ1W4b : Form65 :=
  cmp138 1 jQW4a (.mul jScaleW4a modelQ1W4b) remainQ1W4b
noncomputable def freeR1W4b : Form65 :=
  (.add (.mul coreB140 (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (4))) (.lit (15)))) (.lit (17)))) (.lit (6))))) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-24))) (.mul (.atom 5) (.lit (8))))) (.add (.mul (.atom 1) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (12)))) (.mul (.atom 11) (.lit (-16))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (37)))) (.mul (.atom 11) (.lit (-32))))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-42))) (.mul (.atom 5) (.lit (14))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (53)))) (.mul (.atom 11) (.lit (-7))))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-18))) (.mul (.atom 5) (.lit (6))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (52)))) (.mul (.atom 11) (.lit (18))))))) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (33)))) (.mul (.atom 11) (.lit (9)))))) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.lit (-9))) (.mul (.atom 5) (.lit (6))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-1)))) (.mul (.atom 5) (.mul (.atom 5) (.lit (-1))))))) (.lit (9))))))))))
noncomputable def modelR1W4b : Form65 :=
  pairW4b RxW4b RvW4b freeR1W4b
noncomputable def remainR1W4b : Form65 :=
  remainW4a
    shiftX1W4a
    shiftV1W4a
    shiftB1W4a
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-34560))) (.mul (.atom 5) (.lit (11520))))) (.mul (.atom 11) (.lit (-4608))))))) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-13824)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (6912)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (24192)))) (.mul (.atom 7) (.lit (-3456)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (6912)))))) (.mul (.atom 2) (.lit (1152)))) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-27648)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (13824)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (48384)))) (.mul (.atom 7) (.lit (-6912)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (13824)))))) (.mul (.atom 2) (.lit (5760)))) (.mul (.atom 2) (.lit (108288))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-13824))) (.mul (.atom 5) (.lit (4608))))) (.mul (.atom 11) (.lit (2304))))))) (.lit (0)) (.lit (0)) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-13824)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (6912)))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (24192)))) (.mul (.atom 7) (.lit (-3456)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (6912)))))) (.mul (.atom 2) (.lit (13248)))) (.mul (.atom 2) (.lit (116928))))
    (pert140 (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-10368))) (.mul (.atom 5) (.lit (3456))))) (.mul (.atom 11) (.lit (3456))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 2) (.lit (2304))))
noncomputable def testR1W4b : Form65 :=
  cmp138 1 jRW4a (.mul jScaleW4a modelR1W4b) remainR1W4b

end QSR.Integration.Ord.AxisField.Lower
