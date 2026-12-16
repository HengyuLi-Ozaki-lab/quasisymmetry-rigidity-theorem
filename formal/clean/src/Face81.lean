import Data81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

noncomputable def xSlot81 (i : ℕ) : Term55 :=
  .mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.inv (.atom 0)) 3)) (.atom (17+i))

noncomputable def block81_0 : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.neg (.mul (.mul (.lit 6) (.pow a 2)) (.mul b (.mul (.pow x 3) N))))
    (.mul (.mul (.lit 6) (.mul (.pow a 2) b)) (.mul (.pow x 2) (.mul y M))))
    (.add (.neg (.mul (.mul (.lit 48) (.mul (.pow a 2) b)) (.mul (.pow x 2) (.mul d r))))
    (.add (.mul (.mul (.lit 32) (.mul (.pow a 2) b)) (.mul (.pow x 2) (.mul p z)))
    (.mul (.mul (.lit 60) (.mul (.pow a 2) b)) (.mul (.pow x 2) (.mul f q))))))
    (.add (.add (.neg (.mul (.mul (.lit 6) (.mul (.pow a 2) b)) (.mul x (.mul (.pow y 2) N))))
    (.mul (.mul (.lit 16) (.mul (.pow a 2) b)) (.mul (.mul x y) (.mul d z))))
    (.add (.neg (.mul (.mul (.lit 16) (.mul (.pow a 2) b)) (.mul (.mul x y) (.mul p r))))
    (.add (.neg (.mul (.mul (.lit 60) (.mul (.pow a 2) b)) (.mul x (.mul y (.pow f 2)))))
    (.mul (.mul (.lit 60) (.mul (.pow a 2) b)) (.mul x (.mul y (.pow q 2))))))))

noncomputable def block81_1 : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  (.add (.add (.add (.mul (.mul (.lit 24) (.mul (.pow a 2) b)) (.mul x (.mul (.pow d 2) q)))
    (.mul (.mul (.lit 96) (.mul (.pow a 2) b)) (.mul (.mul x d) (.mul p f))))
    (.add (.mul (.mul (.lit 120) (.mul (.pow a 2) b)) (.mul x (.mul (.pow p 2) q)))
    (.add (.mul (.mul (.lit 6) (.pow a 2)) (.mul b (.mul (.pow y 3) M)))
    (.neg (.mul (.mul (.lit 32) (.mul (.pow a 2) b)) (.mul (.pow y 2) (.mul d r)))))))
    (.add (.add (.mul (.mul (.lit 48) (.mul (.pow a 2) b)) (.mul (.pow y 2) (.mul p z)))
    (.neg (.mul (.mul (.lit 60) (.mul (.pow a 2) b)) (.mul (.pow y 2) (.mul f q)))))
    (.add (.neg (.mul (.mul (.lit 120) (.mul (.pow a 2) b)) (.mul y (.mul (.pow d 2) f))))
    (.add (.neg (.mul (.mul (.lit 96) (.mul (.pow a 2) b)) (.mul (.mul y d) (.mul p q))))
    (.neg (.mul (.mul (.lit 24) (.mul (.pow a 2) b)) (.mul y (.mul (.pow p 2) f))))))))

noncomputable def block81_2 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.mul (.mul (.lit 12) a) (.mul (.pow w 2) (.mul (.pow x 3) N)))
    (.neg (.mul (.mul (.lit 12) (.mul a (.pow w 2))) (.mul (.pow x 2) (.mul y M)))))
    (.add (.mul (.mul (.lit 96) (.mul a (.pow w 2))) (.mul (.pow x 2) (.mul d r)))
    (.add (.neg (.mul (.mul (.lit 4) (.mul a (.pow w 2))) (.mul (.pow x 2) (.mul p z))))
    (.mul (.mul (.lit 60) (.mul a (.pow w 2))) (.mul (.pow x 2) (.mul f q))))))
    (.add (.add (.mul (.mul (.lit 12) (.mul a (.pow w 2))) (.mul x (.mul (.pow y 2) N)))
    (.neg (.mul (.mul (.lit 92) (.mul a (.pow w 2))) (.mul (.mul x y) (.mul d z)))))
    (.add (.mul (.mul (.lit 92) (.mul a (.pow w 2))) (.mul (.mul x y) (.mul p r)))
    (.add (.neg (.mul (.mul (.lit 60) (.mul a (.pow w 2))) (.mul x (.mul y (.pow f 2)))))
    (.mul (.mul (.lit 60) (.mul a (.pow w 2))) (.mul x (.mul y (.pow q 2))))))))

noncomputable def block81_3 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  (.add (.add (.add (.mul (.mul (.lit 132) (.mul a (.pow w 2))) (.mul x (.mul (.pow d 2) q)))
    (.neg (.mul (.mul (.lit 12) (.mul a (.pow w 2))) (.mul (.mul x d) (.mul p f)))))
    (.add (.mul (.mul (.lit 120) (.mul a (.pow w 2))) (.mul x (.mul (.pow p 2) q)))
    (.add (.neg (.mul (.mul (.lit 12) a) (.mul (.pow w 2) (.mul (.pow y 3) M))))
    (.mul (.mul (.lit 4) (.mul a (.pow w 2))) (.mul (.pow y 2) (.mul d r))))))
    (.add (.add (.neg (.mul (.mul (.lit 96) (.mul a (.pow w 2))) (.mul (.pow y 2) (.mul p z))))
    (.neg (.mul (.mul (.lit 60) (.mul a (.pow w 2))) (.mul (.pow y 2) (.mul f q)))))
    (.add (.neg (.mul (.mul (.lit 120) (.mul a (.pow w 2))) (.mul y (.mul (.pow d 2) f))))
    (.add (.mul (.mul (.lit 12) (.mul a (.pow w 2))) (.mul (.mul y d) (.mul p q)))
    (.neg (.mul (.mul (.lit 132) (.mul a (.pow w 2))) (.mul y (.mul (.pow p 2) f))))))))

noncomputable def block81_4 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let l : Term55 := .atom 4
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.neg (.mul (.mul (.lit 21) (.mul a w)) (.mul l (.mul (.pow x 3) M))))
    (.neg (.mul (.mul (.lit 21) (.mul a w)) (.mul (.mul l (.pow x 2)) (.mul y N)))))
    (.add (.neg (.mul (.mul (.lit 210) (.mul a w)) (.mul (.mul l (.pow x 2)) (.mul d z))))
    (.add (.neg (.mul (.mul (.lit 84) (.mul a w)) (.mul (.mul l (.pow x 2)) (.mul p r))))
    (.neg (.mul (.mul (.lit 63) (.mul a w)) (.mul l (.mul (.pow x 2) (.pow f 2))))))))
    (.add (.add (.neg (.mul (.mul (.lit 63) (.mul a w)) (.mul l (.mul (.pow x 2) (.pow q 2)))))
    (.neg (.mul (.mul (.lit 21) (.mul a w)) (.mul (.mul l x) (.mul (.pow y 2) M)))))
    (.add (.neg (.mul (.mul (.mul (.lit 126) a) (.mul w l)) (.mul (.mul x y) (.mul d r))))
    (.add (.neg (.mul (.mul (.mul (.lit 126) a) (.mul w l)) (.mul (.mul x y) (.mul p z))))
    (.neg (.mul (.mul (.lit 378) (.mul a w)) (.mul (.mul l x) (.mul (.pow d 2) f))))))))

noncomputable def block81_5 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let l : Term55 := .atom 4
  let u : Term55 := .atom 7
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 378) a) (.mul w l)) (.mul (.mul x d) (.mul p q))))
    (.neg (.mul (.mul (.lit 21) (.mul a w)) (.mul l (.mul (.pow y 3) N)))))
    (.add (.neg (.mul (.mul (.lit 84) (.mul a w)) (.mul (.mul l (.pow y 2)) (.mul d z))))
    (.add (.neg (.mul (.mul (.lit 210) (.mul a w)) (.mul (.mul l (.pow y 2)) (.mul p r))))
    (.neg (.mul (.mul (.lit 63) (.mul a w)) (.mul l (.mul (.pow y 2) (.pow f 2))))))))
    (.add (.add (.neg (.mul (.mul (.lit 63) (.mul a w)) (.mul l (.mul (.pow y 2) (.pow q 2)))))
    (.neg (.mul (.mul (.mul (.lit 378) a) (.mul w l)) (.mul (.mul y d) (.mul p f)))))
    (.add (.neg (.mul (.mul (.lit 378) (.mul a w)) (.mul (.mul l y) (.mul (.pow p 2) q))))
    (.add (.mul (.mul (.lit 3) a) (.mul u (.mul (.pow x 3) M)))
    (.mul (.mul (.lit 3) (.mul a u)) (.mul (.pow x 2) (.mul y N)))))))

noncomputable def block81_6 : Term55 :=
  let a : Term55 := .atom 2
  let u : Term55 := .atom 7
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.mul (.mul (.lit 30) (.mul a u)) (.mul (.pow x 2) (.mul d z)))
    (.mul (.mul (.lit 12) (.mul a u)) (.mul (.pow x 2) (.mul p r))))
    (.add (.mul (.mul (.lit 9) a) (.mul u (.mul (.pow x 2) (.pow f 2))))
    (.add (.mul (.mul (.lit 9) a) (.mul u (.mul (.pow x 2) (.pow q 2))))
    (.mul (.mul (.lit 3) (.mul a u)) (.mul x (.mul (.pow y 2) M))))))
    (.add (.add (.mul (.mul (.lit 18) (.mul a u)) (.mul (.mul x y) (.mul d r)))
    (.mul (.mul (.lit 18) (.mul a u)) (.mul (.mul x y) (.mul p z))))
    (.add (.mul (.mul (.lit 54) (.mul a u)) (.mul x (.mul (.pow d 2) f)))
    (.add (.mul (.mul (.lit 54) (.mul a u)) (.mul (.mul x d) (.mul p q)))
    (.mul (.mul (.lit 3) a) (.mul u (.mul (.pow y 3) N)))))))

noncomputable def block81_7 : Term55 :=
  let a : Term55 := .atom 2
  let u : Term55 := .atom 7
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.mul (.mul (.lit 12) (.mul a u)) (.mul (.pow y 2) (.mul d z)))
    (.mul (.mul (.lit 30) (.mul a u)) (.mul (.pow y 2) (.mul p r))))
    (.add (.mul (.mul (.lit 9) a) (.mul u (.mul (.pow y 2) (.pow f 2))))
    (.add (.mul (.mul (.lit 9) a) (.mul u (.mul (.pow y 2) (.pow q 2))))
    (.mul (.mul (.lit 54) (.mul a u)) (.mul (.mul y d) (.mul p f))))))
    (.add (.add (.mul (.mul (.lit 54) (.mul a u)) (.mul y (.mul (.pow p 2) q)))
    (.mul (.mul (.lit 22) a) (.mul (.pow x 4) M)))
    (.add (.mul (.mul (.lit 64) a) (.mul (.pow x 3) (.mul y N)))
    (.add (.mul (.mul (.lit 308) a) (.mul (.pow x 3) (.mul d z)))
    (.mul (.mul (.lit 214) a) (.mul (.pow x 3) (.mul p r)))))))

noncomputable def block81_8 : Term55 :=
  let a : Term55 := .atom 2
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.neg (.mul (.mul (.lit 60) a) (.mul (.pow x 3) (.pow f 2))))
    (.mul (.mul (.lit 72) a) (.mul (.pow x 3) (.pow q 2))))
    (.add (.neg (.mul (.mul (.lit 2) a) (.mul (.pow x 2) (.mul (.pow y 2) M))))
    (.add (.mul (.mul (.lit 550) (.mul a (.pow x 2))) (.mul y (.mul d r)))
    (.mul (.mul (.lit 6) (.mul a (.pow x 2))) (.mul y (.mul p z))))))
    (.add (.add (.mul (.mul (.lit 120) (.mul a (.pow x 2))) (.mul y (.mul f q)))
    (.neg (.mul (.mul (.lit 72) a) (.mul (.pow x 2) (.mul (.pow d 2) f)))))
    (.add (.mul (.mul (.lit 666) (.mul a (.pow x 2))) (.mul d (.mul p q)))
    (.add (.neg (.mul (.mul (.lit 174) a) (.mul (.pow x 2) (.mul (.pow p 2) f))))
    (.mul (.mul (.lit 64) a) (.mul x (.mul (.pow y 3) N)))))))

noncomputable def block81_9 : Term55 :=
  let a : Term55 := .atom 2
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  (.add (.add (.add (.neg (.mul (.mul (.lit 226) (.mul a x)) (.mul (.pow y 2) (.mul d z))))
    (.mul (.mul (.lit 478) (.mul a x)) (.mul (.pow y 2) (.mul p r))))
    (.add (.neg (.mul (.mul (.lit 96) a) (.mul x (.mul (.pow y 2) (.pow f 2)))))
    (.add (.mul (.mul (.lit 270) a) (.mul x (.mul (.pow y 2) (.pow q 2))))
    (.mul (.mul (.lit 210) (.mul a x)) (.mul y (.mul (.pow d 2) q))))))
    (.add (.add (.neg (.mul (.mul (.lit 102) (.mul a x)) (.mul (.mul y d) (.mul p f))))
    (.mul (.mul (.lit 912) (.mul a x)) (.mul y (.mul (.pow p 2) q))))
    (.add (.neg (.mul (.mul (.lit 288) a) (.mul x (.pow d 4))))
    (.add (.neg (.mul (.mul (.lit 204) a) (.mul x (.mul (.pow d 2) (.pow p 2)))))
    (.mul (.mul (.lit 84) a) (.mul x (.pow p 4)))))))

noncomputable def block81_10 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let v : Term55 := .atom 8
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  (.add (.add (.add (.neg (.mul (.mul (.lit 24) a) (.mul (.pow y 4) M)))
    (.mul (.mul (.lit 16) a) (.mul (.pow y 3) (.mul d r))))
    (.add (.neg (.mul (.mul (.lit 258) a) (.mul (.pow y 3) (.mul p z))))
    (.add (.neg (.mul (.mul (.lit 114) a) (.mul (.pow y 3) (.mul f q))))
    (.neg (.mul (.mul (.lit 258) a) (.mul (.pow y 2) (.mul (.pow d 2) f)))))))
    (.add (.add (.mul (.mul (.lit 18) (.mul a (.pow y 2))) (.mul d (.mul p q)))
    (.neg (.mul (.mul (.lit 516) a) (.mul (.pow y 2) (.mul (.pow p 2) f)))))
    (.add (.neg (.mul (.mul (.lit 48) a) (.mul y (.mul (.pow d 3) p))))
    (.add (.neg (.mul (.mul (.lit 48) a) (.mul y (.mul d (.pow p 3)))))
    (.neg (.mul (.mul (.lit 6) w) (.mul v (.mul (.pow x 3) M))))))))

noncomputable def block81_11 : Term55 :=
  let w : Term55 := W74
  let v : Term55 := .atom 8
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.neg (.mul (.mul (.lit 6) (.mul w v)) (.mul (.pow x 2) (.mul y N))))
    (.neg (.mul (.mul (.lit 60) (.mul w v)) (.mul (.pow x 2) (.mul d z)))))
    (.add (.neg (.mul (.mul (.lit 24) (.mul w v)) (.mul (.pow x 2) (.mul p r))))
    (.add (.neg (.mul (.mul (.lit 18) w) (.mul v (.mul (.pow x 2) (.pow f 2)))))
    (.neg (.mul (.mul (.lit 18) w) (.mul v (.mul (.pow x 2) (.pow q 2))))))))
    (.add (.add (.neg (.mul (.mul (.lit 6) (.mul w v)) (.mul x (.mul (.pow y 2) M))))
    (.neg (.mul (.mul (.lit 36) (.mul w v)) (.mul (.mul x y) (.mul d r)))))
    (.add (.neg (.mul (.mul (.lit 36) (.mul w v)) (.mul (.mul x y) (.mul p z))))
    (.add (.neg (.mul (.mul (.lit 108) (.mul w v)) (.mul x (.mul (.pow d 2) f))))
    (.neg (.mul (.mul (.lit 108) (.mul w v)) (.mul (.mul x d) (.mul p q))))))))

noncomputable def block81_12 : Term55 :=
  let w : Term55 := W74
  let v : Term55 := .atom 8
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let N : Term55 := z77 4
  (.add (.add (.neg (.mul (.mul (.lit 6) w) (.mul v (.mul (.pow y 3) N))))
    (.add (.neg (.mul (.mul (.lit 24) (.mul w v)) (.mul (.pow y 2) (.mul d z))))
    (.neg (.mul (.mul (.lit 60) (.mul w v)) (.mul (.pow y 2) (.mul p r))))))
    (.add (.add (.neg (.mul (.mul (.lit 18) w) (.mul v (.mul (.pow y 2) (.pow f 2)))))
    (.neg (.mul (.mul (.lit 18) w) (.mul v (.mul (.pow y 2) (.pow q 2))))))
    (.add (.neg (.mul (.mul (.lit 108) (.mul w v)) (.mul (.mul y d) (.mul p f))))
    (.neg (.mul (.mul (.lit 108) (.mul w v)) (.mul y (.mul (.pow p 2) q)))))))

noncomputable def top81 : Term55 :=
  (.add (.add (.add block81_0
    (.add block81_1
    block81_2))
    (.add block81_3
    (.add block81_4
    block81_5)))
    (.add (.add block81_6
    (.add block81_7
    block81_8))
    (.add (.add block81_9
    block81_10)
    (.add block81_11
    block81_12))))

noncomputable def rem81 : Term55 :=
  .sub (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) syn81)
       (.mul (.pow (.atom 0) 10) top81)

end QSR.Integration.Ord.AxisField.Lower
