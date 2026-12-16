import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def rawH2l : Term55 :=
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
  let j : Term55 := xCode2g.der.der.der
  let y : Term55 := yCode2g
  let v : Term55 := yCode2g.der
  let g : Term55 := yCode2g.der.der
  let i : Term55 := yCode2g.der.der.der
  (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit 84) (.mul (.pow a 4) b)) (.mul lam (.mul t (.pow x 2))))
    (.mul (.mul (.lit 72) (.mul (.pow a 4) b)) (.mul lam (.mul t p))))
    (.add (.neg (.mul (.mul (.lit 3328) (.pow a 4)) (.mul w (.pow x 3))))
    (.mul (.mul (.lit 3824) (.pow a 4)) (.mul w (.mul x p)))))
    (.add (.add (.mul (.mul (.lit 216) (.pow a 4)) (.mul w f))
    (.neg (.mul (.mul (.lit 48) (.pow a 4)) (.mul t (.mul r6 (.pow x 2))))))
    (.add (.neg (.mul (.mul (.lit 288) (.pow a 4)) (.mul t (.mul r6 p))))
    (.add (.neg (.mul (.mul (.lit 96) (.pow a 4)) (.mul t (.pow x 2))))
    (.mul (.mul (.lit 160) (.pow a 4)) (.mul t p))))))
    (.add (.add (.add (.neg (.mul (.lit 1248) (.mul (.pow a 4) (.pow x 4))))
    (.mul (.mul (.lit 2704) (.pow a 4)) (.mul (.pow x 2) p)))
    (.add (.neg (.mul (.mul (.lit 752) (.pow a 4)) (.mul x f)))
    (.add (.neg (.mul (.lit 752) (.mul (.pow a 4) (.pow p 2))))
    (.neg (.mul (.lit 48) (.mul (.pow a 4) j))))))
    (.add (.add (.mul (.mul (.lit 6) (.mul (.pow a 3) (.pow b 2))) (.mul lam (.mul (.pow t 2) y)))
    (.mul (.mul (.lit 12) (.mul (.pow a 3) b)) (.mul (.pow t 2) (.mul r6 y))))
    (.add (.neg (.mul (.mul (.lit 48) (.pow a 3)) (.mul b (.mul (.pow t 2) y))))
    (.add (.mul (.mul (.lit 24) (.mul (.pow a 3) b)) (.mul t (.mul r8 (.pow x 2))))
    (.mul (.mul (.lit 144) (.mul (.pow a 3) b)) (.mul t (.mul r8 p))))))))
    (.add (.add (.add (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow a 3) b)) (.mul t (.mul (.pow x 2) y))))
    (.neg (.mul (.mul (.lit 48) (.mul (.pow a 3) b)) (.mul t (.mul x v)))))
    (.add (.mul (.mul (.lit 48) (.mul (.pow a 3) b)) (.mul t (.mul p y)))
    (.add (.mul (.mul (.lit 240) (.mul (.pow a 3) lam)) (.mul (.pow w 2) (.mul t (.pow x 2))))
    (.neg (.mul (.mul (.lit 96) (.mul (.pow a 3) lam)) (.mul w (.mul (.pow t 2) x)))))))
    (.add (.add (.neg (.mul (.mul (.lit 384) (.mul (.pow a 3) lam)) (.mul (.mul w t) (.mul x p))))
    (.neg (.mul (.mul (.lit 240) (.pow a 3)) (.mul lam (.mul (.pow x 2) y)))))
    (.add (.neg (.mul (.mul (.lit 48) (.pow a 3)) (.mul lam (.mul x v))))
    (.add (.mul (.mul (.lit 48) (.pow a 3)) (.mul lam (.mul p y)))
    (.mul (.mul (.lit 216) (.mul (.pow a 3) w)) (.mul t (.mul r7 p)))))))
    (.add (.add (.add (.mul (.mul (.lit 36) (.pow a 3)) (.mul (.pow t 2) (.mul r7 x)))
    (.mul (.mul (.lit 144) (.mul (.pow a 3) t)) (.mul r7 (.mul x p))))
    (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow a 2) (.pow b 2))) (.mul (.pow t 2) (.mul r8 y))))
    (.add (.mul (.mul (.lit 6) (.mul (.pow a 2) b)) (.mul (.mul lam (.pow w 2)) (.mul (.pow t 2) y)))
    (.mul (.mul (.lit 21) (.mul (.pow a 2) b)) (.mul lam (.mul t (.pow y 2)))))))
    (.add (.add (.neg (.mul (.mul (.lit 36) (.mul (.pow a 2) b)) (.mul (.mul w (.pow t 2)) (.mul r7 y))))
    (.mul (.mul (.lit 18) (.mul (.pow a 2) (.pow lam 2))) (.mul w (.mul t v))))
    (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow a 2) (.pow w 2))) (.mul (.pow t 2) (.mul r6 y))))
    (.add (.mul (.mul (.lit 24) (.pow a 2)) (.mul (.pow w 2) (.mul (.pow t 2) y)))
    (.neg (.mul (.mul (.lit 120) (.mul (.pow a 2) (.pow w 2))) (.mul t (.mul (.pow x 2) y))))))))))
    (.add (.add (.add (.add (.add (.neg (.mul (.mul (.lit 120) (.mul (.pow a 2) (.pow w 2))) (.mul t (.mul x v))))
    (.mul (.mul (.lit 120) (.mul (.pow a 2) (.pow w 2))) (.mul t (.mul p y))))
    (.add (.mul (.mul (.lit 120) (.mul (.pow a 2) w)) (.mul (.pow t 2) (.mul x y)))
    (.mul (.mul (.lit 12) (.pow a 2)) (.mul w (.mul (.pow t 2) v)))))
    (.add (.add (.mul (.mul (.lit 168) (.mul (.pow a 2) w)) (.mul t (.mul (.pow x 2) v)))
    (.mul (.mul (.lit 144) (.mul (.pow a 2) w)) (.mul (.mul t x) (.mul p y))))
    (.add (.mul (.mul (.lit 120) (.mul (.pow a 2) w)) (.mul t (.mul x g)))
    (.add (.neg (.mul (.mul (.lit 120) (.mul (.pow a 2) w)) (.mul t (.mul f y))))
    (.neg (.mul (.mul (.lit 544) (.pow a 2)) (.mul w (.mul x (.pow y 2)))))))))
    (.add (.add (.add (.mul (.mul (.lit 584) (.pow a 2)) (.mul w (.mul y v)))
    (.mul (.mul (.lit 96) (.pow a 2)) (.mul (.pow t 2) (.mul (.pow x 2) y))))
    (.add (.mul (.mul (.lit 24) (.pow a 2)) (.mul (.pow t 2) (.mul x v)))
    (.add (.mul (.mul (.lit 48) (.pow a 2)) (.mul (.pow t 2) (.mul p y)))
    (.neg (.mul (.mul (.lit 12) (.pow a 2)) (.mul (.pow t 2) g))))))
    (.add (.add (.neg (.mul (.mul (.lit 12) (.pow a 2)) (.mul t (.mul r6 (.pow y 2)))))
    (.neg (.mul (.mul (.lit 96) (.pow a 2)) (.mul t (.mul (.pow x 2) g)))))
    (.add (.neg (.mul (.mul (.lit 96) (.mul (.pow a 2) t)) (.mul x (.mul p v))))
    (.add (.mul (.mul (.lit 96) (.mul (.pow a 2) t)) (.mul x (.mul f y)))
    (.neg (.mul (.mul (.lit 48) (.pow a 2)) (.mul t (.mul x i)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 96) (.pow a 2)) (.mul t (.mul (.pow p 2) y)))
    (.neg (.mul (.mul (.lit 48) (.pow a 2)) (.mul t (.mul p g)))))
    (.add (.mul (.mul (.lit 48) (.pow a 2)) (.mul t (.mul f v)))
    (.add (.mul (.mul (.lit 48) (.pow a 2)) (.mul t (.mul j y)))
    (.mul (.mul (.lit 36) (.pow a 2)) (.mul t (.pow y 2))))))
    (.add (.add (.neg (.mul (.mul (.lit 192) (.pow a 2)) (.mul (.pow x 2) (.pow y 2))))
    (.mul (.mul (.lit 616) (.pow a 2)) (.mul x (.mul y v))))
    (.add (.neg (.mul (.mul (.lit 36) (.pow a 2)) (.mul p (.pow y 2))))
    (.add (.neg (.mul (.mul (.lit 164) (.pow a 2)) (.mul y g)))
    (.neg (.mul (.lit 140) (.mul (.pow a 2) (.pow v 2))))))))
    (.add (.add (.add (.mul (.mul (.lit 12) (.mul a b)) (.mul (.mul (.pow w 2) (.pow t 2)) (.mul r8 y)))
    (.mul (.mul (.lit 6) (.mul a b)) (.mul t (.mul r8 (.pow y 2)))))
    (.add (.neg (.mul (.mul (.lit 6) a) (.mul b (.mul t (.pow y 3)))))
    (.add (.mul (.mul (.lit 60) (.mul a lam)) (.mul (.pow w 2) (.mul t (.pow y 2))))
    (.neg (.mul (.mul (.lit 96) (.mul a lam)) (.mul (.mul w t) (.mul y v)))))))
    (.add (.add (.neg (.mul (.mul (.lit 60) a) (.mul lam (.pow y 3))))
    (.mul (.mul (.lit 36) (.mul a t)) (.mul r7 (.mul y v))))
    (.add (.neg (.mul (.mul (.lit 30) (.pow w 2)) (.mul t (.pow y 3))))
    (.add (.mul (.mul (.lit 78) w) (.mul t (.mul (.pow y 2) v)))
    (.mul (.lit 30) (.pow y 4)))))))))

noncomputable def remH2l : Term55 :=
  .sub (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) HP74) rawH2l

end QSR.Integration.Ord.AxisField.Lower
