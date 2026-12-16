import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def rawP2j : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let w : Term55 := W74
  let t : Term55 := .pow (.atom 0) 2
  let x : Term55 := xCode2g
  let p : Term55 := xCode2g.der
  let f : Term55 := xCode2g.der.der
  let y : Term55 := yCode2g
  let v : Term55 := yCode2g.der
  let g : Term55 := yCode2g.der.der
  (.add (.add (.add (.add (.mul (.mul (.lit 4) (.pow a 3)) (.mul b (.mul t (.pow x 2))))
    (.mul (.mul (.lit 12) (.pow a 2)) (.mul w (.mul (.pow t 2) x))))
    (.add (.mul (.mul (.lit 8) (.pow a 2)) (.mul w (.mul t (.pow x 3))))
    (.mul (.mul (.lit 8) (.mul (.pow a 2) w)) (.mul t (.mul x p)))))
    (.add (.add (.mul (.mul (.lit 4) (.pow a 2)) (.mul (.pow t 2) p))
    (.neg (.mul (.mul (.lit 32) (.pow a 2)) (.mul t (.mul (.pow x 2) p)))))
    (.add (.mul (.mul (.lit 16) (.pow a 2)) (.mul t (.mul x f)))
    (.add (.mul (.mul (.lit 16) (.pow a 2)) (.mul t (.pow p 2)))
    (.neg (.mul (.mul (.lit 20) (.pow a 2)) (.mul (.pow x 2) y)))))))
    (.add (.add (.add (.mul (.mul (.lit 28) (.pow a 2)) (.mul x v))
    (.mul (.mul (.lit 4) (.pow a 2)) (.mul p y)))
    (.add (.neg (.mul (.lit 4) (.mul (.pow a 2) g)))
    (.add (.mul (.mul (.lit 1) a) (.mul b (.mul t (.pow y 2))))
    (.mul (.mul (.lit 2) w) (.mul t (.mul x (.pow y 2)))))))
    (.add (.add (.mul (.mul (.lit 2) w) (.mul t (.mul y v)))
    (.neg (.mul (.mul (.lit 8) t) (.mul x (.mul y v)))))
    (.add (.mul (.mul (.lit 4) t) (.mul y g))
    (.add (.mul (.lit 4) (.mul t (.pow v 2)))
    (.mul (.lit 3) (.pow y 3)))))))

noncomputable def remP2j : Term55 :=
  .sub (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) P81) rawP2j

end QSR.Integration.Ord.AxisField.Lower
