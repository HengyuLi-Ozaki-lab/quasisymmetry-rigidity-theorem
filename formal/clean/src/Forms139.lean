import Assembly138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


noncomputable def varU139 : Form65 :=
  (.add (.mul (.atom 1) (.mul (.atom 13) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (-4))))) (.lit (-4))))) (.add (.mul (.atom 12) (.lit (8))) (.add (.mul (.atom 14) (.lit (4))) (.add (.mul (.atom 15) (.lit (4))) (.lit (4))))))
noncomputable def varF139 : Form65 :=
  (.add (.mul (.atom 1) (.add (.mul (.atom 13) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (4)))) (.lit (4)))) (.lit (12)))) (.mul (.atom 14) (.add (.mul (.atom 12) (.lit (8))) (.lit (4)))))) (.add (.mul (.atom 12) (.lit (-8))) (.add (.mul (.atom 14) (.lit (-4))) (.add (.mul (.atom 16) (.lit (4))) (.lit (-4))))))
noncomputable def varL139 : Form65 :=
  (.add (.mul (.atom 1) (.add (.mul (.atom 13) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (-4))))) (.lit (-4)))))) (.lit (-8)))) (.mul (.atom 12) (.mul (.atom 14) (.lit (4)))))) (.add (.mul (.atom 12) (.lit (-16))) (.add (.mul (.atom 14) (.lit (-8))) (.add (.mul (.atom 17) (.lit (4))) (.lit (-8))))))
noncomputable def varM139 : Form65 :=
  (.add (.mul (.atom 1) (.add (.mul (.atom 13) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (-4)))) (.add (.mul (.atom 12) (.lit (4))) (.mul (.atom 14) (.lit (-4)))))) (.lit (4)))) (.mul (.atom 12) (.mul (.atom 14) (.lit (4)))))) (.mul (.atom 12) (.lit (-4))))
noncomputable def varN139 : Form65 :=
  (.add (.mul (.atom 1) (.add (.mul (.atom 13) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (8)))) (.add (.mul (.atom 14) (.lit (12))) (.lit (4))))) (.lit (-8)))) (.mul (.atom 14) (.add (.mul (.atom 14) (.lit (4))) (.lit (4)))))) (.add (.mul (.atom 14) (.lit (-4))) (.lit (-4))))
noncomputable def varX139 : Form65 :=
  (.mul (.atom 13) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (-4)))) (.mul (.atom 12) (.lit (4)))))
noncomputable def varV139 : Form65 :=
  (.mul (.atom 13) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (8)))) (.add (.mul (.atom 14) (.lit (4))) (.lit (4)))))
noncomputable def varB139 : Form65 :=
  (.mul (.atom 13) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (4)))) (.lit (4)))) (.lit (4))))
noncomputable def varA139 : Form65 :=
  (.mul (.atom 13) (.mul (.atom 9) (.lit (4))))
noncomputable def varR139 : Form65 :=
  (.mul (.atom 13) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.lit (4)))))))
noncomputable def varJ139 : Form65 :=
  (.mul (.atom 0) (.mul (.atom 13) (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (24))) (.mul (.atom 5) (.lit (-8)))))))))
noncomputable def noise139 (p q r s t u : Form65) : Form65 :=
  .add (.mul (.atom 13) p) (.add (.mul (.atom 9) q)
    (.add (.mul (.add (.atom 14) (.lit 1)) r) (.add (.mul (.atom 15) s)
      (.add (.mul (.atom 12) t) (.mul (.add (.atom 1) (.lit 1)) u)))))
noncomputable def err139 (p q r s t u v w y : Form65) : Form65 :=
  .add (.mul p varU139) (.add (.mul q varF139)
    (.add (.mul r varL139) (.add (.mul s varM139)
      (.add (.mul t varN139) (.add (.mul u varX139) (.add (.mul v varV139)
        (.add (.mul w varB139) (.mul y varA139))))))))
noncomputable def linC139 : Form65 :=
  (.add (.mul (.lit (1)) varU139) (.add (.mul (.lit (-1)) varX139) (.mul (.lit (5)) varR139)))
noncomputable def gapC139 : Form65 :=
  err139
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.add (.mul (.atom 1) (.lit (-1))) (.lit (1))))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (1)))) (.mul (.atom 11) (.lit (1)))))))) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.add (.mul (.atom 1) (.lit (6))) (.lit (-5)))))))
noncomputable def cmpC139 : Form65 :=
  cmp138 1 (.mul (.lit (4)) fullP133) linC139 gapC139
noncomputable def linH139 : Form65 :=
  (.add (.mul (.lit (-1)) varU139) (.add (.mul (.lit (1)) varF139) (.add (.mul (.lit (-1)) varL139) (.add (.mul (.lit (1)) varX139) (.add (.mul (.lit (2)) varV139) (.add (.mul (.lit (5)) varB139) (.mul (.lit (3)) varR139)))))))
noncomputable def gapH139 : Form65 :=
  err139
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 0) (.add (.mul (.atom 9) (.add (.mul (.atom 2) (.mul (.atom 4) (.lit (3)))) (.mul (.atom 8) (.lit (6))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-10)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-10))))))) (.mul (.atom 9) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (-3)))) (.mul (.atom 11) (.lit (15)))))))) (.lit (-9))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (10)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (10))))))) (.lit (6))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.add (.mul (.atom 1) (.lit (3))) (.lit (-3))))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.add (.mul (.atom 1) (.lit (6))) (.lit (-6))))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (-6))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (-15)))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (3)))) (.mul (.atom 11) (.lit (-30)))))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 10) (.mul (.atom 2) (.lit (6)))) (.mul (.atom 11) (.lit (-30)))))))) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.add (.mul (.atom 1) (.lit (9))) (.lit (-9)))))))
noncomputable def cmpH139 : Form65 :=
  cmp138 1 (.mul (.lit (4)) fullH133) (.mul (.lit (3)) linH139) gapH139
noncomputable def linG139 : Form65 :=
  (.add (.mul (.lit (2)) varU139) (.add (.mul (.lit (1)) varL139) (.add (.mul (.lit (-3)) varM139) (.add (.mul (.lit (-2)) varN139) (.add (.mul (.lit (-2)) varX139) (.add (.mul (.lit (1)) varV139) (.add (.mul (.lit (-1)) varB139) (.add (.mul (.lit (5)) varR139) (.mul (.lit (1)) varJ139)))))))))
noncomputable def gapG139 : Form65 :=
  err139
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (-12))))) (.lit (-12)))) (.mul (.atom 9) (.mul (.atom 4) (.lit (-12)))))) (.mul (.atom 11) (.mul (.atom 11) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (24))))) (.lit (24))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 4) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (36))))) (.lit (-126)))) (.mul (.atom 9) (.mul (.atom 2) (.lit (192)))))) (.mul (.atom 7) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (-12))))) (.lit (18))))))) (.mul (.atom 11) (.mul (.atom 8) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (24))))) (.lit (-36))))))) (.mul (.atom 2) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (-61))))) (.lit (78))))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 2) (.lit (24)))) (.lit (0)) (.lit (0)) (.mul (.atom 2) (.lit (-24))))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 9) (.mul (.atom 4) (.lit (12)))) (.mul (.atom 3) (.lit (12))))) (.mul (.atom 11) (.mul (.atom 11) (.lit (-24)))))) (.add (.mul (.atom 11) (.add (.mul (.atom 9) (.mul (.atom 2) (.lit (76)))) (.mul (.atom 4) (.lit (-42))))) (.mul (.atom 7) (.lit (6)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-12)))))) (.mul (.atom 2) (.lit (4)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 2) (.lit (12)))) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 9) (.mul (.atom 4) (.lit (-12)))) (.mul (.atom 3) (.lit (-12))))) (.mul (.atom 11) (.mul (.atom 11) (.lit (24)))))) (.add (.mul (.atom 11) (.add (.mul (.atom 9) (.mul (.atom 2) (.lit (76)))) (.mul (.atom 4) (.lit (-42))))) (.mul (.atom 7) (.lit (6)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-12)))))) (.mul (.atom 2) (.lit (52)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 2) (.lit (-24)))) (.mul (.atom 2) (.lit (-12))))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 11) (.add (.mul (.atom 4) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (6))))) (.lit (42)))) (.mul (.atom 0) (.mul (.atom 11) (.lit (-24)))))) (.add (.mul (.atom 7) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (6))))) (.lit (-6)))) (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 3) (.lit (12)))))))) (.mul (.atom 11) (.mul (.atom 8) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (-12))))) (.lit (12))))))) (.mul (.atom 2) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.lit (33))))) (.lit (14))))))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 2) (.lit (-60)))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 2) (.lit (24)))))) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (60))) (.lit (-24)))) (.lit (24)))))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 2) (.add (.mul (.atom 0) (.mul (.atom 10) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (-48)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (24))))))) (.lit (12)))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-12))) (.lit (12)))) (.lit (-12)))))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 13) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (48)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-24)))))))) (.add (.mul (.atom 11) (.mul (.atom 11) (.lit (120)))) (.mul (.atom 2) (.mul (.atom 3) (.lit (-60))))))) (.add (.mul (.atom 11) (.mul (.atom 4) (.lit (-42)))) (.mul (.atom 7) (.lit (6)))))) (.mul (.atom 11) (.mul (.atom 8) (.lit (-12)))))) (.mul (.atom 2) (.lit (160))))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 2) (.add (.mul (.atom 1) (.lit (12))) (.lit (12)))))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (72))) (.mul (.atom 5) (.lit (-24))))) (.mul (.atom 11) (.add (.mul (.atom 12) (.lit (-36))) (.lit (60)))))) (.mul (.atom 11) (.lit (36))))))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 1) (.lit (36))) (.lit (72))))))))) (.mul (.atom 10) (.mul (.atom 2) (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 4) (.lit (-72))) (.mul (.atom 5) (.lit (24))))) (.add (.mul (.atom 4) (.lit (72))) (.mul (.atom 5) (.lit (-24)))))) (.add (.mul (.atom 4) (.lit (-72))) (.mul (.atom 5) (.lit (24)))))) (.mul (.atom 11) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.lit (-60))) (.lit (60)))) (.lit (-60)))))))))
noncomputable def cmpG139 : Form65 :=
  cmp138 1 (.mul (.lit (4)) fullG133) (.mul (.mul (.lit 12) (.atom 2)) linG139) gapG139
noncomputable def linU139 : Form65 :=
  (.add (.mul (.lit (2)) varU139) (.add (.mul (.lit (1)) varF139) (.add (.mul (.lit (1)) varL139) (.add (.mul (.lit (-1)) varX139) (.add (.mul (.lit (-1)) varV139) (.add (.mul (.lit (-1)) varB139) (.mul (.lit (4)) varR139)))))))
noncomputable def gapU139 : Form65 :=
  err139
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.add (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.lit (-4)))))) (.lit (-1))))) (.lit (0)) (.mul (.atom 1) (.lit (-1))) (.lit (0)) (.lit (0)) (.lit (1)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (-1)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.add (.mul (.atom 1) (.lit (-1))) (.lit (1))))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.add (.mul (.atom 1) (.lit (-1))) (.lit (1))))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (1)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.add (.mul (.atom 1) (.lit (4))) (.lit (-4)))))))
noncomputable def cmpU139 : Form65 :=
  cmp138 1 (diff131 drive131 varU139) linU139 gapU139
noncomputable def linM139 : Form65 :=
  (.add (.mul (.lit (-3)) varM139) (.mul (.lit (-1)) varN139))
noncomputable def gapM139 : Form65 :=
  err139
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.lit (1)))) (.lit (0)) (.mul (.atom 1) (.lit (1))) (.lit (0)) (.lit (0)) (.lit (-1)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.lit (-1)))) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 1) (.lit (1))) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.lit (-2))) (.lit (0)) (.mul (.atom 1) (.lit (-2))) (.lit (1)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (-3)))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (-1))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (2))))) (.mul (.atom 1) (.mul (.atom 1) (.lit (1)))))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 12) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.lit (-4))))))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.add (.mul (.atom 1) (.lit (4))) (.lit (4)))))))) (.lit (0)))
noncomputable def cmpM139 : Form65 :=
  cmp138 1 (diff131 drive131 varM139) linM139 gapM139
noncomputable def linN139 : Form65 :=
  (.add (.mul (.lit (1)) varM139) (.mul (.lit (-1)) varN139))
noncomputable def gapN139 : Form65 :=
  err139
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.lit (3)))) (.lit (0)) (.mul (.atom 1) (.lit (2))) (.lit (0)) (.lit (0)) (.lit (-1)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.lit (-3))) (.lit (0)) (.lit (0)) (.lit (1)))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.lit (-3))) (.lit (0)) (.lit (0)) (.lit (2)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (2)))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.lit (2)))))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (-2)))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (-1))))) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (1))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.mul (.atom 1) (.lit (1))))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 14) (.lit (-4))) (.lit (4)))) (.lit (4)))))))) (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.lit (-4))))))))
noncomputable def cmpN139 : Form65 :=
  cmp138 1 (diff131 drive131 varN139) linN139 gapN139
noncomputable def linX139 : Form65 :=
  (.add (.mul (.lit (-1)) varX139) (.mul (.lit (-1)) varV139))
noncomputable def gapX139 : Form65 :=
  err139
    (noise139 (.lit (1)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.lit (-4)))) (.lit (0)) (.mul (.atom 1) (.lit (1))) (.lit (0)) (.mul (.atom 1) (.lit (2))) (.lit (-1)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
noncomputable def cmpX139 : Form65 :=
  cmp138 1 (diff131 drive131 varX139) linX139 gapX139
noncomputable def linV139 : Form65 :=
  (.add (.mul (.lit (1)) varX139) (.mul (.lit (1)) varV139))
noncomputable def gapV139 : Form65 :=
  err139
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (1)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.lit (6)))) (.lit (0)) (.mul (.atom 1) (.lit (1))) (.lit (0)) (.lit (0)) (.lit (1)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.lit (-1))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
noncomputable def cmpV139 : Form65 :=
  cmp138 1 (diff131 drive131 varV139) linV139 gapV139
noncomputable def linB139 : Form65 :=
  (.add (.mul (.lit (-1)) varX139) (.mul (.lit (-1)) varV139))
noncomputable def gapB139 : Form65 :=
  err139
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.mul (.atom 1) (.mul (.atom 1) (.mul (.atom 1) (.lit (2))))) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.add (.mul (.atom 1) (.lit (1))) (.lit (1))))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (1)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
noncomputable def cmpB139 : Form65 :=
  cmp138 1 (diff131 drive131 varB139) linB139 gapB139
noncomputable def linR139 : Form65 :=
  (.lit 0)
noncomputable def gapR139 : Form65 :=
  err139
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.lit (1)))))) (.lit (0)) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.lit (2)))))) (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 2) (.lit (-1))))))
noncomputable def cmpR139 : Form65 :=
  cmp138 1 (diff131 drive131 varR139) linR139 gapR139
noncomputable def linJ139 : Form65 :=
  (.lit 0)
noncomputable def gapJ139 : Form65 :=
  err139
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)) (.lit (0)))
    (noise139 (.lit (0)) (.lit (0)) (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (6))) (.mul (.atom 5) (.lit (-2)))))))) (.lit (0)) (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (12))) (.mul (.atom 5) (.lit (-4)))))))) (.mul (.atom 0) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 4) (.lit (-6))) (.mul (.atom 5) (.lit (2))))))))
noncomputable def cmpJ139 : Form65 :=
  cmp138 1 (diff131 drive131 varJ139) linJ139 gapJ139

end QSR.Integration.Ord.AxisField.Lower
