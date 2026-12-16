import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def rawH2j : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let lam : Term55 := .atom 4
  let w : Term55 := W74
  let t : Term55 := .pow (.atom 0) 2
  let r7 : Term55 := .atom 7
  let x : Term55 := xCode2g
  let p : Term55 := xCode2g.der
  let f : Term55 := xCode2g.der.der
  let j : Term55 := xCode2g.der.der.der
  let y : Term55 := yCode2g
  let v : Term55 := yCode2g.der
  let g : Term55 := yCode2g.der.der
  let i : Term55 := yCode2g.der.der.der
  (.add (.add (.add (.add (.add (.neg (.mul (.lit 624) (.mul (.pow a 4) (.pow x 4))))
    (.mul (.mul (.lit 1352) (.pow a 4)) (.mul (.pow x 2) p)))
    (.add (.neg (.mul (.mul (.lit 376) (.pow a 4)) (.mul x f)))
    (.add (.neg (.mul (.lit 376) (.mul (.pow a 4) (.pow p 2))))
    (.neg (.mul (.lit 24) (.mul (.pow a 4) j))))))
    (.add (.add (.neg (.mul (.mul (.lit 12) (.mul (.pow a 3) b)) (.mul t (.mul (.pow x 2) y))))
    (.neg (.mul (.mul (.lit 24) (.mul (.pow a 3) b)) (.mul t (.mul x v)))))
    (.add (.mul (.mul (.lit 24) (.mul (.pow a 3) b)) (.mul t (.mul p y)))
    (.add (.neg (.mul (.mul (.lit 192) (.mul (.pow a 3) lam)) (.mul (.mul w t) (.mul x p))))
    (.mul (.mul (.lit 72) (.mul (.pow a 3) t)) (.mul r7 (.mul x p)))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 60) (.mul (.pow a 2) (.pow w 2))) (.mul t (.mul (.pow x 2) y))))
    (.neg (.mul (.mul (.lit 60) (.mul (.pow a 2) (.pow w 2))) (.mul t (.mul x v)))))
    (.add (.mul (.mul (.lit 60) (.mul (.pow a 2) (.pow w 2))) (.mul t (.mul p y)))
    (.add (.mul (.mul (.lit 60) (.mul (.pow a 2) w)) (.mul (.pow t 2) (.mul x y)))
    (.mul (.mul (.lit 6) (.pow a 2)) (.mul w (.mul (.pow t 2) v))))))
    (.add (.add (.mul (.mul (.lit 84) (.mul (.pow a 2) w)) (.mul t (.mul (.pow x 2) v)))
    (.add (.mul (.mul (.lit 72) (.mul (.pow a 2) w)) (.mul (.mul t x) (.mul p y)))
    (.mul (.mul (.lit 60) (.mul (.pow a 2) w)) (.mul t (.mul x g)))))
    (.add (.neg (.mul (.mul (.lit 60) (.mul (.pow a 2) w)) (.mul t (.mul f y))))
    (.add (.mul (.mul (.lit 48) (.pow a 2)) (.mul (.pow t 2) (.mul (.pow x 2) y)))
    (.mul (.mul (.lit 12) (.pow a 2)) (.mul (.pow t 2) (.mul x v))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 24) (.pow a 2)) (.mul (.pow t 2) (.mul p y)))
    (.neg (.mul (.mul (.lit 6) (.pow a 2)) (.mul (.pow t 2) g))))
    (.add (.neg (.mul (.mul (.lit 48) (.pow a 2)) (.mul t (.mul (.pow x 2) g))))
    (.add (.neg (.mul (.mul (.lit 48) (.mul (.pow a 2) t)) (.mul x (.mul p v))))
    (.mul (.mul (.lit 48) (.mul (.pow a 2) t)) (.mul x (.mul f y))))))
    (.add (.add (.neg (.mul (.mul (.lit 24) (.pow a 2)) (.mul t (.mul x i))))
    (.mul (.mul (.lit 48) (.pow a 2)) (.mul t (.mul (.pow p 2) y))))
    (.add (.neg (.mul (.mul (.lit 24) (.pow a 2)) (.mul t (.mul p g))))
    (.add (.mul (.mul (.lit 24) (.pow a 2)) (.mul t (.mul f v)))
    (.mul (.mul (.lit 24) (.pow a 2)) (.mul t (.mul j y)))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 96) (.pow a 2)) (.mul (.pow x 2) (.pow y 2))))
    (.mul (.mul (.lit 308) (.pow a 2)) (.mul x (.mul y v))))
    (.add (.neg (.mul (.mul (.lit 18) (.pow a 2)) (.mul p (.pow y 2))))
    (.add (.neg (.mul (.mul (.lit 82) (.pow a 2)) (.mul y g)))
    (.neg (.mul (.lit 70) (.mul (.pow a 2) (.pow v 2)))))))
    (.add (.add (.neg (.mul (.mul (.lit 3) a) (.mul b (.mul t (.pow y 3)))))
    (.add (.neg (.mul (.mul (.lit 48) (.mul a lam)) (.mul (.mul w t) (.mul y v))))
    (.mul (.mul (.lit 18) (.mul a t)) (.mul r7 (.mul y v)))))
    (.add (.neg (.mul (.mul (.lit 15) (.pow w 2)) (.mul t (.pow y 3))))
    (.add (.mul (.mul (.lit 39) w) (.mul t (.mul (.pow y 2) v)))
    (.mul (.lit 15) (.pow y 4))))))))

noncomputable def remH2j : Term55 :=
  .sub (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) HP74) rawH2j

end QSR.Integration.Ord.AxisField.Lower
