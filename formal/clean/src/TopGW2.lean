import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000

noncomputable def faceGW2 : Term55 :=
  let t : Term55 := .pow (.atom 0) 2
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let w : Term55 := W74
  let l : Term55 := .atom 4
  let j7 : Term55 := .atom 7
  let j8 : Term55 := .atom 8
  let u : Term55 := s73
  let x1 : Term55 := kjet78 1
  let x2 : Term55 := kjet78 2
  let x3 : Term55 := kjet78 3
  let x4 : Term55 := kjet78 4
  let y1 : Term55 := z77 1
  let y2 : Term55 := z77 2
  let y3 : Term55 := z77 3
  (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit 150) (.pow t 4)) (.mul (.pow u 4) (.pow x1 2)))
      (.neg (.mul (.mul (.lit 6) (.pow t 4)) (.mul (.pow u 4) x2))))
      (.add (.mul (.mul (.lit 156) (.pow t 4)) (.mul (.pow u 3) (.mul x1 y1)))
      (.add (.mul (.mul (.lit 48) (.pow t 4)) (.mul (.pow u 2) (.pow y1 2)))
      (.neg (.mul (.mul (.lit 96) (.mul (.pow t 3) a)) (.mul (.mul w l) (.mul (.pow u 2) (.pow x1 3))))))))
      (.add (.add (.neg (.mul (.mul (.mul (.lit 222) (.pow t 3)) (.mul a w)) (.mul (.mul l (.pow u 2)) (.mul x1 x2))))
      (.add (.neg (.mul (.mul (.lit 42) (.mul (.pow t 3) a)) (.mul (.mul w l) (.mul (.pow u 2) x3))))
      (.neg (.mul (.mul (.mul (.lit 498) (.pow t 3)) (.mul a w)) (.mul (.mul l u) (.mul (.pow x1 2) y1))))))
      (.add (.neg (.mul (.mul (.mul (.lit 216) (.pow t 3)) (.mul a w)) (.mul (.mul l u) (.mul x1 y2))))
      (.add (.neg (.mul (.mul (.mul (.lit 210) (.pow t 3)) (.mul a w)) (.mul (.mul l u) (.mul x2 y1))))
      (.neg (.mul (.mul (.lit 21) (.mul (.pow t 3) a)) (.mul (.mul w l) (.mul u y3))))))))
      (.add (.add (.add (.neg (.mul (.mul (.lit 216) (.mul (.pow t 3) a)) (.mul (.mul w l) (.mul x1 (.pow y1 2)))))
      (.add (.neg (.mul (.mul (.lit 63) (.mul (.pow t 3) a)) (.mul (.mul w l) (.mul y1 y2))))
      (.mul (.mul (.lit 18) (.mul (.pow t 3) a)) (.mul (.mul j7 (.pow u 2)) (.mul x1 x2)))))
      (.add (.mul (.mul (.lit 6) (.mul (.pow t 3) a)) (.mul j7 (.mul (.pow u 2) x3)))
      (.add (.mul (.mul (.lit 30) (.mul (.pow t 3) a)) (.mul (.mul j7 u) (.mul (.pow x1 2) y1)))
      (.mul (.mul (.lit 24) (.mul (.pow t 3) a)) (.mul (.mul j7 u) (.mul x1 y2))))))
      (.add (.add (.mul (.mul (.lit 30) (.mul (.pow t 3) a)) (.mul (.mul j7 u) (.mul x2 y1)))
      (.add (.mul (.mul (.lit 3) (.mul (.pow t 3) a)) (.mul j7 (.mul u y3)))
      (.mul (.mul (.lit 24) (.mul (.pow t 3) a)) (.mul j7 (.mul x1 (.pow y1 2))))))
      (.add (.mul (.mul (.lit 9) (.mul (.pow t 3) a)) (.mul j7 (.mul y1 y2)))
      (.add (.neg (.mul (.mul (.lit 36) (.mul (.pow t 3) w)) (.mul (.mul j8 (.pow u 2)) (.mul x1 x2))))
      (.neg (.mul (.mul (.lit 12) (.mul (.pow t 3) w)) (.mul j8 (.mul (.pow u 2) x3)))))))))
      (.add (.add (.add (.add (.neg (.mul (.mul (.lit 60) (.mul (.pow t 3) w)) (.mul (.mul j8 u) (.mul (.pow x1 2) y1))))
      (.add (.neg (.mul (.mul (.lit 48) (.mul (.pow t 3) w)) (.mul (.mul j8 u) (.mul x1 y2))))
      (.neg (.mul (.mul (.lit 60) (.mul (.pow t 3) w)) (.mul (.mul j8 u) (.mul x2 y1))))))
      (.add (.neg (.mul (.mul (.lit 6) (.mul (.pow t 3) w)) (.mul j8 (.mul u y3))))
      (.add (.neg (.mul (.mul (.lit 48) (.mul (.pow t 3) w)) (.mul j8 (.mul x1 (.pow y1 2)))))
      (.neg (.mul (.mul (.lit 18) (.mul (.pow t 3) w)) (.mul j8 (.mul y1 y2)))))))
      (.add (.add (.mul (.mul (.lit 72) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul u (.pow x1 4))))
      (.add (.neg (.mul (.mul (.lit 216) (.mul (.pow t 2) (.pow a 3))) (.mul (.mul b u) (.mul (.pow x1 2) x2))))
      (.neg (.mul (.mul (.lit 24) (.mul (.pow t 2) (.pow a 3))) (.mul (.mul b u) (.mul x1 x3))))))
      (.add (.neg (.mul (.mul (.lit 36) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul u (.pow x2 2)))))
      (.add (.mul (.mul (.lit 12) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul u x4)))
      (.neg (.mul (.mul (.lit 72) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul (.pow x1 3) y1))))))))
      (.add (.add (.add (.neg (.mul (.mul (.lit 84) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul (.pow x1 2) y2))))
      (.add (.neg (.mul (.mul (.lit 180) (.mul (.pow t 2) (.pow a 3))) (.mul (.mul b x1) (.mul x2 y1))))
      (.neg (.mul (.mul (.lit 12) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul x1 y3))))))
      (.add (.neg (.mul (.mul (.lit 12) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul x2 y2))))
      (.add (.mul (.mul (.lit 12) (.mul (.pow t 2) (.pow a 3))) (.mul b (.mul x3 y1)))
      (.neg (.mul (.mul (.lit 144) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul u (.pow x1 4))))))))
      (.add (.add (.mul (.mul (.lit 432) (.mul (.pow t 2) (.pow a 2))) (.mul (.mul (.pow w 2) u) (.mul (.pow x1 2) x2)))
      (.add (.mul (.mul (.lit 48) (.mul (.pow t 2) (.pow a 2))) (.mul (.mul (.pow w 2) u) (.mul x1 x3)))
      (.mul (.mul (.lit 72) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul u (.pow x2 2))))))
      (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul u x4))))
      (.add (.mul (.mul (.lit 144) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul (.pow x1 3) y1)))
      (.mul (.mul (.lit 168) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul (.pow x1 2) y2)))))))))
      (.add (.add (.add (.add (.add (.mul (.mul (.lit 360) (.mul (.pow t 2) (.pow a 2))) (.mul (.mul (.pow w 2) x1) (.mul x2 y1)))
      (.mul (.mul (.lit 24) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul x1 y3))))
      (.add (.mul (.mul (.lit 24) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul x2 y2)))
      (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow w 2) (.mul x3 y1))))
      (.neg (.mul (.mul (.lit 712) (.pow t 2)) (.mul (.pow a 2) (.mul (.pow u 2) (.pow x1 4))))))))
      (.add (.add (.mul (.mul (.lit 1616) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow u 2) (.mul (.pow x1 2) x2)))
      (.add (.mul (.mul (.lit 280) (.mul (.pow t 2) (.pow a 2))) (.mul (.pow u 2) (.mul x1 x3)))
      (.mul (.mul (.lit 96) (.pow t 2)) (.mul (.pow a 2) (.mul (.pow u 2) (.pow x2 2))))))
      (.add (.neg (.mul (.mul (.lit 48) (.pow t 2)) (.mul (.pow a 2) (.mul (.pow u 2) x4))))
      (.add (.mul (.mul (.lit 944) (.mul (.pow t 2) (.pow a 2))) (.mul u (.mul (.pow x1 3) y1)))
      (.mul (.mul (.lit 956) (.mul (.pow t 2) (.pow a 2))) (.mul u (.mul (.pow x1 2) y2)))))))
      (.add (.add (.add (.mul (.mul (.lit 1796) (.mul (.pow t 2) (.pow a 2))) (.mul (.mul u x1) (.mul x2 y1)))
      (.add (.mul (.mul (.lit 128) (.mul (.pow t 2) (.pow a 2))) (.mul u (.mul x1 y3)))
      (.mul (.mul (.lit 24) (.mul (.pow t 2) (.pow a 2))) (.mul u (.mul x2 y2)))))
      (.add (.neg (.mul (.mul (.lit 108) (.mul (.pow t 2) (.pow a 2))) (.mul u (.mul x3 y1))))
      (.add (.mul (.mul (.lit 872) (.pow t 2)) (.mul (.pow a 2) (.mul (.pow x1 2) (.pow y1 2))))
      (.mul (.mul (.lit 348) (.mul (.pow t 2) (.pow a 2))) (.mul x1 (.mul y1 y2))))))
      (.add (.add (.mul (.mul (.lit 12) (.pow t 2)) (.mul (.pow a 2) (.mul x2 (.pow y1 2))))
      (.add (.mul (.mul (.lit 12) (.pow t 2)) (.mul (.pow a 2) (.mul y1 y3)))
      (.mul (.mul (.lit 12) (.pow t 2)) (.mul (.pow a 2) (.pow y2 2)))))
      (.add (.mul (.mul (.lit 1560) (.mul t (.pow a 3))) (.mul w (.mul l (.pow x1 5))))
      (.add (.neg (.mul (.mul (.lit 3276) (.mul t (.pow a 3))) (.mul (.mul w l) (.mul (.pow x1 3) x2))))
      (.mul (.mul (.lit 732) (.mul t (.pow a 3))) (.mul (.mul w l) (.mul (.pow x1 2) x3))))))))
      (.add (.add (.add (.add (.mul (.mul (.lit 1320) (.mul t (.pow a 3))) (.mul (.mul w l) (.mul x1 (.pow x2 2))))
      (.add (.neg (.mul (.mul (.lit 84) (.mul t (.pow a 3))) (.mul (.mul w l) (.mul x1 x4))))
      (.neg (.mul (.mul (.lit 252) (.mul t (.pow a 3))) (.mul (.mul w l) (.mul x2 x3))))))
      (.add (.neg (.mul (.mul (.lit 360) t) (.mul (.pow a 3) (.mul j7 (.pow x1 5)))))
      (.add (.mul (.mul (.lit 660) (.mul t (.pow a 3))) (.mul j7 (.mul (.pow x1 3) x2)))
      (.neg (.mul (.mul (.lit 132) (.mul t (.pow a 3))) (.mul j7 (.mul (.pow x1 2) x3)))))))
      (.add (.add (.neg (.mul (.mul (.lit 216) (.mul t (.pow a 3))) (.mul j7 (.mul x1 (.pow x2 2)))))
      (.add (.mul (.mul (.lit 12) (.mul t (.pow a 3))) (.mul j7 (.mul x1 x4)))
      (.mul (.mul (.lit 36) (.mul t (.pow a 3))) (.mul j7 (.mul x2 x3)))))
      (.add (.mul (.mul (.lit 720) (.mul t (.pow a 2))) (.mul w (.mul j8 (.pow x1 5))))
      (.add (.neg (.mul (.mul (.lit 1320) (.mul t (.pow a 2))) (.mul (.mul w j8) (.mul (.pow x1 3) x2))))
      (.mul (.mul (.lit 264) (.mul t (.pow a 2))) (.mul (.mul w j8) (.mul (.pow x1 2) x3)))))))
      (.add (.add (.add (.mul (.mul (.lit 432) (.mul t (.pow a 2))) (.mul (.mul w j8) (.mul x1 (.pow x2 2))))
      (.add (.neg (.mul (.mul (.lit 24) (.mul t (.pow a 2))) (.mul (.mul w j8) (.mul x1 x4))))
      (.neg (.mul (.mul (.lit 72) (.mul t (.pow a 2))) (.mul (.mul w j8) (.mul x2 x3))))))
      (.add (.neg (.mul (.lit 4000) (.mul (.pow a 4) (.pow x1 6))))
      (.add (.mul (.mul (.lit 4672) (.pow a 4)) (.mul (.pow x1 4) x2))
      (.neg (.mul (.mul (.lit 1200) (.pow a 4)) (.mul (.pow x1 3) x3))))))
      (.add (.add (.mul (.mul (.lit 640) (.pow a 4)) (.mul (.pow x1 2) (.pow x2 2)))
      (.add (.mul (.mul (.lit 176) (.pow a 4)) (.mul (.pow x1 2) x4))
      (.neg (.mul (.mul (.lit 384) (.pow a 4)) (.mul x1 (.mul x2 x3))))))
      (.add (.neg (.mul (.lit 384) (.mul (.pow a 4) (.pow x2 3))))
      (.add (.mul (.mul (.lit 48) (.pow a 4)) (.mul x2 x4))
      (.mul (.lit 48) (.mul (.pow a 4) (.pow x3 2))))))))))

noncomputable def remGW2 : Term55 := .sub (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) G81) faceGW2

end QSR.Integration.Ord.AxisField.Lower
