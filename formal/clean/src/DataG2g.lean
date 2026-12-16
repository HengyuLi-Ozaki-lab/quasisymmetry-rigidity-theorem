import Data2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 250000000
set_option maxRecDepth 85000

def comboG2g : Term55 :=
  let a := Term55.atom 2
  let w := W74
  let t := Term55.pow (.atom 0) 2
  let c := Term55.sub (.mul a (.atom 3)) (.mul (.lit 2) (.pow w 2))
  let d := Term55.sub (.sub (.mul a (.atom 7)) (.mul (.mul (.mul (.lit 7) a) (.atom 4)) w))
      (.mul (.mul (.lit 2) (.atom 8)) w)
  let e := Term55.sub P81.der (.mul (.mul (.lit 2) X74) P81)
  let g := Term55.mul (.mul (.lit 12) (.pow a 2)) G81
  let h := Term55.mul (.mul (.mul (.lit 3) t) c) HP74
  let p := Term55.mul (.mul (.mul (.lit 3) t) d) e
  let q := Term55.mul (.mul (.mul (.mul (.mul (.mul (.lit 48) a) (.atom 4)) w) t) X74) P81
  .add (.sub g h) (.sub q p)

def topG2g : Term55 :=
  let a : Term55 := .atom 2
  let x : Term55 := xCode2g
  let p : Term55 := xCode2g.der
  let f : Term55 := xCode2g.der.der
  let j : Term55 := xCode2g.der.der.der
  let y : Term55 := yCode2g
  let y1 : Term55 := yCode2g.der
  let y2 : Term55 := yCode2g.der.der
  let y3 : Term55 := yCode2g.der.der.der
  (.add (.add (.add (.add (.neg (.mul (.lit 768) (.mul (.pow a 4) (.pow x 6))))
    (.add (.mul (.mul (.lit 2688) (.pow a 4)) (.mul (.pow x 4) p))
    (.neg (.mul (.mul (.lit 1184) (.pow a 4)) (.mul (.pow x 3) f)))))
    (.add (.add (.neg (.mul (.mul (.lit 544) (.pow a 4)) (.mul (.pow x 2) (.pow p 2))))
    (.mul (.mul (.lit 448) (.pow a 4)) (.mul (.pow x 2) j)))
    (.add (.mul (.mul (.lit 192) (.pow a 4)) (.mul x (.mul p f)))
    (.neg (.mul (.lit 480) (.mul (.pow a 4) (.pow p 3)))))))
    (.add (.add (.mul (.mul (.lit 96) (.pow a 4)) (.mul p j))
    (.add (.mul (.lit 96) (.mul (.pow a 4) (.pow f 2)))
    (.mul (.mul (.lit 240) (.pow a 2)) (.mul (.pow x 3) (.mul y y1)))))
    (.add (.add (.mul (.mul (.lit 96) (.pow a 2)) (.mul (.pow x 2) (.mul p (.pow y 2))))
    (.neg (.mul (.mul (.lit 488) (.pow a 2)) (.mul (.pow x 2) (.mul y y2)))))
    (.add (.neg (.mul (.mul (.lit 344) (.pow a 2)) (.mul (.pow x 2) (.pow y1 2))))
    (.mul (.mul (.lit 688) (.mul (.pow a 2) x)) (.mul p (.mul y y1)))))))
    (.add (.add (.add (.mul (.mul (.lit 192) (.pow a 2)) (.mul x (.mul f (.pow y 2))))
    (.add (.mul (.mul (.lit 208) (.pow a 2)) (.mul x (.mul y y3)))
    (.mul (.mul (.lit 360) (.pow a 2)) (.mul x (.mul y1 y2)))))
    (.add (.add (.neg (.mul (.mul (.lit 96) (.pow a 2)) (.mul (.pow p 2) (.pow y 2))))
    (.neg (.mul (.mul (.lit 48) (.pow a 2)) (.mul p (.mul y y2)))))
    (.add (.neg (.mul (.mul (.lit 120) (.pow a 2)) (.mul p (.pow y1 2))))
    (.neg (.mul (.mul (.lit 264) (.pow a 2)) (.mul f (.mul y y1)))))))
    (.add (.add (.neg (.mul (.mul (.lit 96) (.pow a 2)) (.mul j (.pow y 2))))
    (.add (.mul (.mul (.lit 24) (.pow a 2)) (.mul y1 y3))
    (.mul (.lit 24) (.mul (.pow a 2) (.pow y2 2)))))
    (.add (.add (.mul (.lit 48) (.mul (.pow x 2) (.pow y 4)))
    (.neg (.mul (.mul (.lit 72) x) (.mul (.pow y 3) y1))))
    (.add (.neg (.mul (.lit 12) (.mul p (.pow y 4))))
    (.mul (.lit 96) (.mul (.pow y 2) (.pow y1 2))))))))

def secondG2g : Term55 :=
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
  let y1 : Term55 := yCode2g.der
  let y2 : Term55 := yCode2g.der.der
  let y3 : Term55 := yCode2g.der.der.der
  (.add (.add (.add (.add (.add (.add (.neg (.mul (.mul (.lit 624) (.pow a 4)) (.mul w (.pow x 5))))
    (.mul (.mul (.lit 400) (.pow a 4)) (.mul w (.mul (.pow x 3) p))))
    (.add (.neg (.mul (.mul (.lit 896) (.pow a 4)) (.mul w (.mul (.pow x 2) f))))
    (.neg (.mul (.mul (.lit 544) (.pow a 4)) (.mul w (.mul x (.pow p 2)))))))
    (.add (.add (.mul (.mul (.lit 304) (.pow a 4)) (.mul w (.mul x j)))
    (.mul (.mul (.lit 768) (.pow a 4)) (.mul w (.mul p f))))
    (.add (.mul (.mul (.lit 480) (.mul (.pow a 4) t)) (.mul r6 (.mul (.pow x 2) p)))
    (.neg (.mul (.mul (.lit 240) (.mul (.pow a 4) t)) (.mul r6 (.mul x f)))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 240) (.pow a 4)) (.mul t (.mul r6 (.pow p 2)))))
    (.mul (.mul (.lit 96) (.pow a 4)) (.mul t (.pow x 4))))
    (.add (.neg (.mul (.mul (.lit 280) (.pow a 4)) (.mul t (.mul (.pow x 2) p))))
    (.mul (.mul (.lit 616) (.pow a 4)) (.mul t (.mul x f)))))
    (.add (.add (.mul (.mul (.lit 456) (.pow a 4)) (.mul t (.pow p 2)))
    (.neg (.mul (.mul (.lit 288) (.mul (.pow a 3) b)) (.mul (.mul t r8) (.mul (.pow x 2) p)))))
    (.add (.mul (.mul (.lit 144) (.mul (.pow a 3) b)) (.mul (.mul t r8) (.mul x f)))
    (.mul (.mul (.lit 144) (.mul (.pow a 3) b)) (.mul t (.mul r8 (.pow p 2))))))))
    (.add (.add (.add (.add (.neg (.mul (.mul (.lit 192) (.mul (.pow a 3) lam)) (.mul (.mul (.pow w 2) t) (.mul (.pow x 2) p))))
    (.mul (.mul (.lit 96) (.mul (.pow a 3) lam)) (.mul (.mul (.pow w 2) t) (.mul x f))))
    (.add (.mul (.mul (.lit 96) (.mul (.pow a 3) lam)) (.mul (.pow w 2) (.mul t (.pow p 2))))
    (.neg (.mul (.mul (.lit 384) (.pow a 3)) (.mul lam (.mul (.pow x 4) y))))))
    (.add (.add (.mul (.mul (.lit 96) (.pow a 3)) (.mul lam (.mul (.pow x 3) y1)))
    (.mul (.mul (.lit 1344) (.mul (.pow a 3) lam)) (.mul (.pow x 2) (.mul p y))))
    (.add (.mul (.mul (.lit 96) (.pow a 3)) (.mul lam (.mul (.pow x 2) y2)))
    (.neg (.mul (.mul (.lit 144) (.mul (.pow a 3) lam)) (.mul x (.mul p y1)))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 480) (.mul (.pow a 3) lam)) (.mul x (.mul f y))))
    (.neg (.mul (.mul (.lit 24) (.pow a 3)) (.mul lam (.mul x y3)))))
    (.add (.neg (.mul (.mul (.lit 384) (.pow a 3)) (.mul lam (.mul (.pow p 2) y))))
    (.neg (.mul (.mul (.lit 24) (.pow a 3)) (.mul lam (.mul p y2))))))
    (.add (.add (.mul (.mul (.lit 24) (.pow a 3)) (.mul lam (.mul f y1)))
    (.mul (.mul (.lit 24) (.pow a 3)) (.mul lam (.mul j y))))
    (.add (.neg (.mul (.mul (.lit 528) (.mul (.pow a 3) w)) (.mul (.mul t r7) (.mul (.pow x 2) p))))
    (.add (.mul (.mul (.lit 264) (.mul (.pow a 3) w)) (.mul (.mul t r7) (.mul x f)))
    (.mul (.mul (.lit 264) (.mul (.pow a 3) w)) (.mul t (.mul r7 (.pow p 2))))))))))
    (.add (.add (.add (.add (.add (.neg (.mul (.mul (.lit 36) (.pow a 2)) (.mul w (.mul (.pow x 3) (.pow y 2)))))
    (.mul (.mul (.lit 248) (.mul (.pow a 2) w)) (.mul (.pow x 2) (.mul y y1))))
    (.add (.neg (.mul (.mul (.lit 616) (.mul (.pow a 2) w)) (.mul x (.mul p (.pow y 2)))))
    (.neg (.mul (.mul (.lit 392) (.mul (.pow a 2) w)) (.mul x (.mul y y2))))))
    (.add (.add (.neg (.mul (.mul (.lit 260) (.pow a 2)) (.mul w (.mul x (.pow y1 2)))))
    (.mul (.mul (.lit 124) (.mul (.pow a 2) w)) (.mul p (.mul y y1))))
    (.add (.mul (.mul (.lit 168) (.pow a 2)) (.mul w (.mul f (.pow y 2))))
    (.mul (.mul (.lit 76) (.pow a 2)) (.mul w (.mul y y3))))))
    (.add (.add (.add (.mul (.mul (.lit 192) (.pow a 2)) (.mul w (.mul y1 y2)))
    (.mul (.mul (.lit 120) (.mul (.pow a 2) t)) (.mul (.mul r6 x) (.mul y y1))))
    (.add (.neg (.mul (.mul (.lit 60) (.mul (.pow a 2) t)) (.mul r6 (.mul y y2))))
    (.neg (.mul (.mul (.lit 60) (.pow a 2)) (.mul t (.mul r6 (.pow y1 2)))))))
    (.add (.add (.mul (.mul (.lit 24) (.pow a 2)) (.mul t (.mul (.pow x 2) (.pow y 2))))
    (.neg (.mul (.mul (.lit 228) (.mul (.pow a 2) t)) (.mul x (.mul y y1)))))
    (.add (.neg (.mul (.mul (.lit 72) (.pow a 2)) (.mul t (.mul p (.pow y 2)))))
    (.mul (.mul (.lit 150) (.pow a 2)) (.mul t (.mul y y2)))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 144) (.pow a 2)) (.mul t (.pow y1 2)))
    (.neg (.mul (.mul (.mul (.lit 72) a) (.mul b t)) (.mul (.mul r8 x) (.mul y y1)))))
    (.add (.mul (.mul (.lit 36) (.mul a b)) (.mul (.mul t r8) (.mul y y2)))
    (.mul (.mul (.lit 36) (.mul a b)) (.mul t (.mul r8 (.pow y1 2))))))
    (.add (.add (.neg (.mul (.mul (.mul (.lit 48) a) (.mul lam (.pow w 2))) (.mul (.mul t x) (.mul y y1))))
    (.mul (.mul (.lit 24) (.mul a lam)) (.mul (.mul (.pow w 2) t) (.mul y y2))))
    (.add (.mul (.mul (.lit 24) (.mul a lam)) (.mul (.pow w 2) (.mul t (.pow y1 2))))
    (.neg (.mul (.mul (.lit 96) a) (.mul lam (.mul (.pow x 2) (.pow y 3))))))))
    (.add (.add (.add (.mul (.mul (.lit 336) (.mul a lam)) (.mul x (.mul (.pow y 2) y1)))
    (.mul (.mul (.lit 24) a) (.mul lam (.mul p (.pow y 3)))))
    (.add (.neg (.mul (.mul (.lit 96) a) (.mul lam (.mul (.pow y 2) y2))))
    (.neg (.mul (.mul (.lit 132) a) (.mul lam (.mul y (.pow y1 2)))))))
    (.add (.add (.neg (.mul (.mul (.mul (.lit 132) a) (.mul w t)) (.mul (.mul r7 x) (.mul y y1))))
    (.mul (.mul (.lit 66) (.mul a w)) (.mul (.mul t r7) (.mul y y2))))
    (.add (.mul (.mul (.lit 66) (.mul a w)) (.mul t (.mul r7 (.pow y1 2))))
    (.add (.mul (.mul (.lit 30) w) (.mul x (.pow y 4)))
    (.neg (.mul (.mul (.lit 117) w) (.mul (.pow y 3) y1))))))))))

def remG2g : Term55 := .sub comboG2g (.add topG2g secondG2g)

end QSR.Integration.Ord.AxisField.Lower
