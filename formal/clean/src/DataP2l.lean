import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def rawP2l : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let lam : Term55 := .atom 4
  let w : Term55 := W74
  let t : Term55 := .pow (.atom 0) 2
  let r6 : Term55 := .atom 6
  let r7 : Term55 := .atom 7
  let r8 : Term55 := .atom 8
  let x : Term55 := xCode2g
  let p : Term55 := xCode2g.der
  let f : Term55 := xCode2g.der.der
  let y : Term55 := yCode2g
  let v : Term55 := yCode2g.der
  let g : Term55 := yCode2g.der.der
  (.add (.add (.add (.add (.add (.mul (.mul (.lit 2) (.pow a 3)) (.mul (.pow b 2) (.mul lam (.pow t 2))))
    (.mul (.mul (.lit 4) (.pow a 3)) (.mul b (.mul (.pow t 2) r6))))
    (.add (.neg (.mul (.mul (.lit 16) (.pow a 3)) (.mul b (.pow t 2))))
    (.mul (.mul (.lit 8) (.pow a 3)) (.mul b (.mul t (.pow x 2))))))
    (.add (.add (.neg (.mul (.mul (.lit 16) (.pow a 3)) (.mul lam (.pow x 2))))
    (.neg (.mul (.mul (.lit 8) (.pow a 2)) (.mul (.pow b 2) (.mul (.pow t 2) r8)))))
    (.add (.mul (.mul (.lit 2) (.mul (.pow a 2) b)) (.mul lam (.mul (.pow w 2) (.pow t 2))))
    (.add (.mul (.mul (.lit 4) (.mul (.pow a 2) b)) (.mul lam (.mul t y)))
    (.neg (.mul (.mul (.lit 12) (.mul (.pow a 2) b)) (.mul w (.mul (.pow t 2) r7))))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 4) (.mul (.pow a 2) (.pow lam 2))) (.mul w (.mul t x))))
    (.neg (.mul (.mul (.lit 8) (.pow a 2)) (.mul (.pow w 2) (.mul (.pow t 2) r6)))))
    (.add (.mul (.mul (.lit 8) (.pow a 2)) (.mul (.pow w 2) (.pow t 2)))
    (.add (.mul (.mul (.lit 24) (.pow a 2)) (.mul w (.mul (.pow t 2) x)))
    (.mul (.mul (.lit 16) (.pow a 2)) (.mul w (.mul t (.pow x 3)))))))
    (.add (.add (.mul (.mul (.lit 16) (.mul (.pow a 2) w)) (.mul t (.mul x p)))
    (.neg (.mul (.mul (.lit 96) (.pow a 2)) (.mul w (.mul x y)))))
    (.add (.mul (.mul (.lit 28) (.pow a 2)) (.mul w v))
    (.add (.mul (.mul (.lit 8) (.pow a 2)) (.mul (.pow t 2) p))
    (.neg (.mul (.mul (.lit 16) (.pow a 2)) (.mul t (.mul r6 y)))))))))
    (.add (.add (.add (.add (.neg (.mul (.mul (.lit 64) (.pow a 2)) (.mul t (.mul (.pow x 2) p))))
    (.mul (.mul (.lit 32) (.pow a 2)) (.mul t (.mul x f))))
    (.add (.mul (.mul (.lit 32) (.pow a 2)) (.mul t (.pow p 2)))
    (.mul (.mul (.lit 24) (.pow a 2)) (.mul t y))))
    (.add (.add (.neg (.mul (.mul (.lit 40) (.pow a 2)) (.mul (.pow x 2) y)))
    (.mul (.mul (.lit 56) (.pow a 2)) (.mul x v)))
    (.add (.mul (.mul (.lit 8) (.pow a 2)) (.mul p y))
    (.add (.neg (.mul (.lit 8) (.mul (.pow a 2) g)))
    (.mul (.mul (.lit 4) (.mul a b)) (.mul (.pow w 2) (.mul (.pow t 2) r8)))))))
    (.add (.add (.add (.mul (.mul (.lit 8) (.mul a b)) (.mul t (.mul r8 y)))
    (.mul (.mul (.lit 2) a) (.mul b (.mul t (.pow y 2)))))
    (.add (.neg (.mul (.mul (.lit 4) a) (.mul lam (.pow y 2))))
    (.add (.mul (.mul (.lit 12) (.mul a w)) (.mul t (.mul r7 y)))
    (.mul (.mul (.lit 4) w) (.mul t (.mul x (.pow y 2)))))))
    (.add (.add (.mul (.mul (.lit 4) w) (.mul t (.mul y v)))
    (.neg (.mul (.mul (.lit 16) t) (.mul x (.mul y v)))))
    (.add (.mul (.mul (.lit 8) t) (.mul y g))
    (.add (.mul (.lit 8) (.mul t (.pow v 2)))
    (.mul (.lit 6) (.pow y 3))))))))

noncomputable def remP2l : Term55 :=
  .sub (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) P81) rawP2l

end QSR.Integration.Ord.AxisField.Lower
