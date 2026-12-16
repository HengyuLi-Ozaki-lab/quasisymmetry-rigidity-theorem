import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000

noncomputable def faceHW2 : Term55 :=
  let t : Term55 := .pow (.atom 0) 2
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let w : Term55 := W74
  let u : Term55 := s73
  let x1 : Term55 := kjet78 1
  let x2 : Term55 := kjet78 2
  let x3 : Term55 := kjet78 3
  let x4 : Term55 := kjet78 4
  let y1 : Term55 := z77 1
  let y2 : Term55 := z77 2
  let y3 : Term55 := z77 3
  (.add (.add (.add (.add (.add (.mul (.mul (.lit 20) (.mul (.pow t 3) a)) (.mul b (.mul (.pow u 2) (.pow x1 2))))
      (.mul (.mul (.lit 20) (.mul (.pow t 3) a)) (.mul b (.mul (.pow u 2) x2))))
      (.add (.mul (.mul (.lit 60) (.mul (.pow t 3) a)) (.mul (.mul b u) (.mul x1 y1)))
      (.mul (.mul (.lit 10) (.mul (.pow t 3) a)) (.mul b (.mul u y2)))))
      (.add (.add (.mul (.mul (.lit 10) (.pow t 3)) (.mul a (.mul b (.pow y1 2))))
      (.mul (.mul (.lit 20) (.pow t 3)) (.mul (.pow w 2) (.mul (.pow u 2) (.pow x1 2)))))
      (.add (.mul (.mul (.lit 20) (.pow t 3)) (.mul (.pow w 2) (.mul (.pow u 2) x2)))
      (.mul (.mul (.lit 60) (.mul (.pow t 3) (.pow w 2))) (.mul u (.mul x1 y1))))))
      (.add (.add (.add (.mul (.mul (.lit 10) (.pow t 3)) (.mul (.pow w 2) (.mul u y2)))
      (.mul (.mul (.lit 10) (.pow t 3)) (.mul (.pow w 2) (.pow y1 2))))
      (.add (.mul (.mul (.lit 24) (.pow t 3)) (.mul (.pow u 3) (.pow x1 2)))
      (.mul (.mul (.lit 24) (.pow t 3)) (.mul (.pow u 3) x2))))
      (.add (.add (.mul (.mul (.lit 72) (.pow t 3)) (.mul (.pow u 2) (.mul x1 y1)))
      (.mul (.mul (.lit 12) (.pow t 3)) (.mul (.pow u 2) y2)))
      (.add (.mul (.mul (.lit 12) (.pow t 3)) (.mul u (.pow y1 2)))
      (.add (.mul (.mul (.lit 200) t) (.mul (.pow a 3) (.mul b (.pow x1 4))))
      (.neg (.mul (.mul (.lit 280) (.mul t (.pow a 3))) (.mul b (.mul (.pow x1 2) x2)))))))))
      (.add (.add (.add (.add (.mul (.mul (.lit 40) (.mul t (.pow a 3))) (.mul b (.mul x1 x3)))
      (.mul (.mul (.lit 40) t) (.mul (.pow a 3) (.mul b (.pow x2 2)))))
      (.add (.mul (.mul (.lit 200) t) (.mul (.pow a 2) (.mul (.pow w 2) (.pow x1 4))))
      (.neg (.mul (.mul (.lit 280) (.mul t (.pow a 2))) (.mul (.pow w 2) (.mul (.pow x1 2) x2))))))
      (.add (.add (.mul (.mul (.lit 40) (.mul t (.pow a 2))) (.mul (.pow w 2) (.mul x1 x3)))
      (.mul (.mul (.lit 40) t) (.mul (.pow a 2) (.mul (.pow w 2) (.pow x2 2)))))
      (.add (.mul (.mul (.lit 312) t) (.mul (.pow a 2) (.mul u (.pow x1 4))))
      (.neg (.mul (.mul (.lit 552) (.mul t (.pow a 2))) (.mul u (.mul (.pow x1 2) x2)))))))
      (.add (.add (.add (.mul (.mul (.lit 24) (.mul t (.pow a 2))) (.mul u (.mul x1 x3)))
      (.mul (.mul (.lit 12) t) (.mul (.pow a 2) (.mul u (.pow x2 2)))))
      (.add (.mul (.mul (.lit 12) t) (.mul (.pow a 2) (.mul u x4)))
      (.neg (.mul (.mul (.lit 72) t) (.mul (.pow a 2) (.mul (.pow x1 3) y1))))))
      (.add (.add (.neg (.mul (.mul (.lit 84) t) (.mul (.pow a 2) (.mul (.pow x1 2) y2))))
      (.neg (.mul (.mul (.lit 180) (.mul t (.pow a 2))) (.mul x1 (.mul x2 y1)))))
      (.add (.neg (.mul (.mul (.lit 12) t) (.mul (.pow a 2) (.mul x1 y3))))
      (.add (.neg (.mul (.mul (.lit 12) t) (.mul (.pow a 2) (.mul x2 y2))))
      (.mul (.mul (.lit 12) t) (.mul (.pow a 2) (.mul x3 y1)))))))))

noncomputable def remHW2 : Term55 := .sub (.mul (.mul (.lit 3) (.atom 2)) H81) faceHW2

end QSR.Integration.Ord.AxisField.Lower
