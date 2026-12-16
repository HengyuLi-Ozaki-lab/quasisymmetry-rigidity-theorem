import Cost82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

noncomputable def null82 : Term55 :=
  .add (.pow (xSlot81 1) 2) (.pow (z77 1) 2)

noncomputable def block82_0 : Term55 :=
  let a : Term55 := .atom 2
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let c : Term55 := null82
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.mul (.mul (.lit 6) a) (.mul x f))
    (.add (.mul (.mul (.lit 6) a) (.mul y q))
    (.mul (.lit 6) (.mul a c))))
    (.add (.neg (.mul (.mul (.lit 21) (.pow x 2)) (.mul d e)))
    (.add (.mul (.mul (.lit 18) x) (.mul y (.mul p e)))
    (.mul (.mul (.lit 6) (.pow y 2)) (.mul d e)))))

noncomputable def block82_1 : Term55 :=
  let a : Term55 := .atom 2
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.mul (.mul (.lit 6) a) (.mul x z))
    (.add (.mul (.mul (.lit 6) a) (.mul y r))
    (.mul (.mul (.lit 18) a) (.mul d f))))
    (.add (.add (.mul (.mul (.lit 18) a) (.mul p q))
    (.neg (.mul (.mul (.lit 48) x) (.mul (.pow d 2) e))))
    (.add (.mul (.mul (.lit 30) x) (.mul (.pow p 2) e))
    (.mul (.mul (.lit 30) y) (.mul d (.mul p e))))))

noncomputable def block82_2 : Term55 :=
  let a : Term55 := .atom 2
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.mul (.mul (.lit 6) a) (.mul x M))
    (.add (.mul (.mul (.lit 6) a) (.mul y N))
    (.mul (.mul (.lit 24) a) (.mul d z))))
    (.add (.mul (.mul (.lit 24) a) (.mul p r))
    (.add (.neg (.mul (.lit 48) (.mul (.pow d 3) e)))
    (.mul (.mul (.lit 60) d) (.mul (.pow p 2) e)))))

noncomputable def block82_3 : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let w : Term55 := W74
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.add (.mul (.mul (.lit 10) a) (.mul b (.mul (.pow d 2) e)))
    (.mul (.mul (.lit 10) a) (.mul b (.mul (.pow p 2) e))))
    (.add (.neg (.mul (.mul (.lit 6) a) (.mul x r)))
    (.mul (.mul (.lit 6) a) (.mul y z))))
    (.add (.add (.neg (.mul (.mul (.lit 6) a) (.mul d q)))
    (.mul (.mul (.lit 6) a) (.mul p f)))
    (.add (.mul (.mul (.lit 10) (.pow w 2)) (.mul (.pow d 2) e))
    (.add (.mul (.mul (.lit 10) (.pow w 2)) (.mul (.pow p 2) e))
    (.neg (.mul (.mul (.lit 45) x) (.mul d (.mul p e))))))))

noncomputable def block82_4 : Term55 :=
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let e : Term55 := .pow (.atom 0) 2
  (.add (.mul (.mul (.lit 3) y) (.mul (.pow d 2) e))
    (.mul (.mul (.lit 12) y) (.mul (.pow p 2) e)))

noncomputable def block82_5 : Term55 :=
  let a : Term55 := .atom 2
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.mul (.mul (.lit 6) a) (.mul d z))
    (.mul (.mul (.lit 6) a) (.mul p r)))
    (.add (.neg (.mul (.lit 24) (.mul (.pow d 3) e)))
    (.mul (.mul (.lit 3) d) (.mul (.pow p 2) e))))

noncomputable def block82_6 : Term55 :=
  let a : Term55 := .atom 2
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.mul (.mul (.lit 6) a) (.mul d M))
    (.mul (.mul (.lit 6) a) (.mul p N)))

noncomputable def block82_7 : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let t : Term55 := .inv (.atom 0)
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let c : Term55 := null82
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  (.add (.add (.add (.mul (.mul (.lit 48) (.mul (.pow a 4) (.pow t 4))) (.mul d (.mul p c)))
    (.neg (.mul (.mul (.lit 6) (.pow a 3)) (.mul b (.mul (.pow x 3) N)))))
    (.add (.mul (.mul (.lit 6) (.mul (.pow a 3) b)) (.mul (.pow x 2) (.mul y M)))
    (.neg (.mul (.mul (.lit 48) (.mul (.pow a 3) b)) (.mul (.pow x 2) (.mul d r))))))
    (.add (.add (.mul (.mul (.lit 32) (.mul (.pow a 3) b)) (.mul (.pow x 2) (.mul p z)))
    (.neg (.mul (.mul (.lit 6) (.mul (.pow a 3) b)) (.mul x (.mul (.pow y 2) N)))))
    (.add (.mul (.mul (.lit 16) (.mul (.pow a 3) b)) (.mul (.mul x y) (.mul d z)))
    (.add (.neg (.mul (.mul (.lit 16) (.mul (.pow a 3) b)) (.mul (.mul x y) (.mul p r))))
    (.mul (.mul (.lit 24) (.mul (.pow a 3) b)) (.mul x (.mul (.pow d 2) q)))))))

noncomputable def block82_8 : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let w : Term55 := W74
  let t : Term55 := .inv (.atom 0)
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let c : Term55 := null82
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  (.add (.add (.add (.mul (.mul (.lit 96) (.mul (.pow a 3) b)) (.mul (.mul x d) (.mul p f)))
    (.mul (.mul (.lit 120) (.mul (.pow a 3) b)) (.mul x (.mul (.pow p 2) q))))
    (.add (.mul (.mul (.lit 6) (.pow a 3)) (.mul b (.mul (.pow y 3) M)))
    (.neg (.mul (.mul (.lit 32) (.mul (.pow a 3) b)) (.mul (.pow y 2) (.mul d r))))))
    (.add (.add (.mul (.mul (.lit 48) (.mul (.pow a 3) b)) (.mul (.pow y 2) (.mul p z)))
    (.neg (.mul (.mul (.lit 120) (.mul (.pow a 3) b)) (.mul y (.mul (.pow d 2) f)))))
    (.add (.neg (.mul (.mul (.lit 96) (.mul (.pow a 3) b)) (.mul (.mul y d) (.mul p q))))
    (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow a 3) b)) (.mul y (.mul (.pow p 2) f))))
    (.mul (.mul (.lit 474) (.mul (.pow a 3) w)) (.mul (.pow t 2) (.mul (.pow d 2) c)))))))

noncomputable def block82_9 : Term55 :=
  let a : Term55 := .atom 2
  let b : Term55 := .atom 3
  let w : Term55 := W74
  let t : Term55 := .inv (.atom 0)
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let c : Term55 := null82
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.add (.mul (.mul (.lit 54) (.mul (.pow a 3) w)) (.mul (.pow t 2) (.mul (.pow p 2) c)))
    (.neg (.mul (.mul (.lit 464) (.mul (.pow a 2) b)) (.mul (.mul (.pow x 2) (.pow d 2)) (.mul p e)))))
    (.add (.mul (.mul (.lit 120) (.mul (.pow a 2) b)) (.mul (.pow x 2) (.mul (.pow p 3) e)))
    (.mul (.mul (.lit 86) (.mul (.pow a 2) b)) (.mul (.mul x y) (.mul (.pow d 3) e)))))
    (.add (.add (.neg (.mul (.mul (.mul (.lit 290) (.pow a 2)) (.mul b x)) (.mul (.mul y d) (.mul (.pow p 2) e))))
    (.neg (.mul (.mul (.lit 208) (.mul (.pow a 2) b)) (.mul (.mul (.pow y 2) (.pow d 2)) (.mul p e)))))
    (.add (.mul (.mul (.lit 12) (.pow a 2)) (.mul (.pow w 2) (.mul (.pow x 3) N)))
    (.add (.neg (.mul (.mul (.lit 12) (.mul (.pow a 2) (.pow w 2))) (.mul (.pow x 2) (.mul y M))))
    (.mul (.mul (.lit 96) (.mul (.pow a 2) (.pow w 2))) (.mul (.pow x 2) (.mul d r)))))))

noncomputable def block82_10 : Term55 :=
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
  (.add (.add (.add (.neg (.mul (.mul (.lit 4) (.mul (.pow a 2) (.pow w 2))) (.mul (.pow x 2) (.mul p z))))
    (.mul (.mul (.lit 12) (.mul (.pow a 2) (.pow w 2))) (.mul x (.mul (.pow y 2) N))))
    (.add (.neg (.mul (.mul (.lit 92) (.mul (.pow a 2) (.pow w 2))) (.mul (.mul x y) (.mul d z))))
    (.mul (.mul (.lit 92) (.mul (.pow a 2) (.pow w 2))) (.mul (.mul x y) (.mul p r)))))
    (.add (.add (.mul (.mul (.lit 132) (.mul (.pow a 2) (.pow w 2))) (.mul x (.mul (.pow d 2) q)))
    (.neg (.mul (.mul (.lit 12) (.mul (.pow a 2) (.pow w 2))) (.mul (.mul x d) (.mul p f)))))
    (.add (.mul (.mul (.lit 120) (.mul (.pow a 2) (.pow w 2))) (.mul x (.mul (.pow p 2) q)))
    (.add (.neg (.mul (.mul (.lit 12) (.pow a 2)) (.mul (.pow w 2) (.mul (.pow y 3) M))))
    (.mul (.mul (.lit 4) (.mul (.pow a 2) (.pow w 2))) (.mul (.pow y 2) (.mul d r)))))))

noncomputable def block82_11 : Term55 :=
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
  (.add (.add (.add (.neg (.mul (.mul (.lit 96) (.mul (.pow a 2) (.pow w 2))) (.mul (.pow y 2) (.mul p z))))
    (.neg (.mul (.mul (.lit 120) (.mul (.pow a 2) (.pow w 2))) (.mul y (.mul (.pow d 2) f)))))
    (.add (.mul (.mul (.lit 12) (.mul (.pow a 2) (.pow w 2))) (.mul (.mul y d) (.mul p q)))
    (.neg (.mul (.mul (.lit 132) (.mul (.pow a 2) (.pow w 2))) (.mul y (.mul (.pow p 2) f))))))
    (.add (.add (.neg (.mul (.mul (.lit 21) (.mul (.pow a 2) w)) (.mul l (.mul (.pow x 3) M))))
    (.neg (.mul (.mul (.lit 21) (.mul (.pow a 2) w)) (.mul (.mul l (.pow x 2)) (.mul y N)))))
    (.add (.neg (.mul (.mul (.lit 210) (.mul (.pow a 2) w)) (.mul (.mul l (.pow x 2)) (.mul d z))))
    (.add (.neg (.mul (.mul (.lit 84) (.mul (.pow a 2) w)) (.mul (.mul l (.pow x 2)) (.mul p r))))
    (.neg (.mul (.mul (.lit 21) (.mul (.pow a 2) w)) (.mul (.mul l x) (.mul (.pow y 2) M))))))))

noncomputable def block82_12 : Term55 :=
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
  let N : Term55 := z77 4
  (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 126) (.pow a 2)) (.mul w l)) (.mul (.mul x y) (.mul d r))))
    (.neg (.mul (.mul (.mul (.lit 126) (.pow a 2)) (.mul w l)) (.mul (.mul x y) (.mul p z)))))
    (.add (.neg (.mul (.mul (.lit 378) (.mul (.pow a 2) w)) (.mul (.mul l x) (.mul (.pow d 2) f))))
    (.neg (.mul (.mul (.mul (.lit 378) (.pow a 2)) (.mul w l)) (.mul (.mul x d) (.mul p q))))))
    (.add (.add (.neg (.mul (.mul (.lit 21) (.mul (.pow a 2) w)) (.mul l (.mul (.pow y 3) N))))
    (.neg (.mul (.mul (.lit 84) (.mul (.pow a 2) w)) (.mul (.mul l (.pow y 2)) (.mul d z)))))
    (.add (.neg (.mul (.mul (.lit 210) (.mul (.pow a 2) w)) (.mul (.mul l (.pow y 2)) (.mul p r))))
    (.add (.neg (.mul (.mul (.mul (.lit 378) (.pow a 2)) (.mul w l)) (.mul (.mul y d) (.mul p f))))
    (.neg (.mul (.mul (.lit 378) (.mul (.pow a 2) w)) (.mul (.mul l y) (.mul (.pow p 2) q))))))))

noncomputable def block82_13 : Term55 :=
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
  (.add (.add (.add (.mul (.mul (.lit 3) (.pow a 2)) (.mul u (.mul (.pow x 3) M)))
    (.mul (.mul (.lit 3) (.mul (.pow a 2) u)) (.mul (.pow x 2) (.mul y N))))
    (.add (.mul (.mul (.lit 30) (.mul (.pow a 2) u)) (.mul (.pow x 2) (.mul d z)))
    (.mul (.mul (.lit 12) (.mul (.pow a 2) u)) (.mul (.pow x 2) (.mul p r)))))
    (.add (.add (.mul (.mul (.lit 3) (.mul (.pow a 2) u)) (.mul x (.mul (.pow y 2) M)))
    (.mul (.mul (.lit 18) (.mul (.pow a 2) u)) (.mul (.mul x y) (.mul d r))))
    (.add (.mul (.mul (.lit 18) (.mul (.pow a 2) u)) (.mul (.mul x y) (.mul p z)))
    (.add (.mul (.mul (.lit 54) (.mul (.pow a 2) u)) (.mul x (.mul (.pow d 2) f)))
    (.mul (.mul (.lit 54) (.mul (.pow a 2) u)) (.mul (.mul x d) (.mul p q)))))))

noncomputable def block82_14 : Term55 :=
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
  (.add (.add (.add (.mul (.mul (.lit 3) (.pow a 2)) (.mul u (.mul (.pow y 3) N)))
    (.mul (.mul (.lit 12) (.mul (.pow a 2) u)) (.mul (.pow y 2) (.mul d z))))
    (.add (.mul (.mul (.lit 30) (.mul (.pow a 2) u)) (.mul (.pow y 2) (.mul p r)))
    (.mul (.mul (.lit 54) (.mul (.pow a 2) u)) (.mul (.mul y d) (.mul p f)))))
    (.add (.add (.mul (.mul (.lit 54) (.mul (.pow a 2) u)) (.mul y (.mul (.pow p 2) q)))
    (.mul (.mul (.lit 22) (.pow a 2)) (.mul (.pow x 4) M)))
    (.add (.mul (.mul (.lit 64) (.pow a 2)) (.mul (.pow x 3) (.mul y N)))
    (.add (.mul (.mul (.lit 308) (.pow a 2)) (.mul (.pow x 3) (.mul d z)))
    (.mul (.mul (.lit 214) (.pow a 2)) (.mul (.pow x 3) (.mul p r)))))))

noncomputable def block82_15 : Term55 :=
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
  (.add (.add (.add (.neg (.mul (.mul (.lit 2) (.pow a 2)) (.mul (.pow x 2) (.mul (.pow y 2) M))))
    (.mul (.mul (.lit 550) (.mul (.pow a 2) (.pow x 2))) (.mul y (.mul d r))))
    (.add (.mul (.mul (.lit 6) (.mul (.pow a 2) (.pow x 2))) (.mul y (.mul p z)))
    (.neg (.mul (.mul (.lit 72) (.pow a 2)) (.mul (.pow x 2) (.mul (.pow d 2) f))))))
    (.add (.add (.mul (.mul (.lit 666) (.mul (.pow a 2) (.pow x 2))) (.mul d (.mul p q)))
    (.neg (.mul (.mul (.lit 174) (.pow a 2)) (.mul (.pow x 2) (.mul (.pow p 2) f)))))
    (.add (.mul (.mul (.lit 64) (.pow a 2)) (.mul x (.mul (.pow y 3) N)))
    (.add (.neg (.mul (.mul (.lit 226) (.mul (.pow a 2) x)) (.mul (.pow y 2) (.mul d z))))
    (.mul (.mul (.lit 478) (.mul (.pow a 2) x)) (.mul (.pow y 2) (.mul p r)))))))

noncomputable def block82_16 : Term55 :=
  let a : Term55 := .atom 2
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let c : Term55 := null82
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  (.add (.add (.add (.mul (.mul (.lit 210) (.mul (.pow a 2) x)) (.mul y (.mul (.pow d 2) q)))
    (.neg (.mul (.mul (.lit 102) (.mul (.pow a 2) x)) (.mul (.mul y d) (.mul p f)))))
    (.add (.mul (.mul (.lit 912) (.mul (.pow a 2) x)) (.mul y (.mul (.pow p 2) q)))
    (.neg (.mul (.mul (.lit 288) (.pow a 2)) (.mul x (.mul (.pow d 2) c))))))
    (.add (.add (.mul (.mul (.lit 84) (.pow a 2)) (.mul x (.mul (.pow p 2) c)))
    (.neg (.mul (.mul (.lit 24) (.pow a 2)) (.mul (.pow y 4) M))))
    (.add (.mul (.mul (.lit 16) (.pow a 2)) (.mul (.pow y 3) (.mul d r)))
    (.add (.neg (.mul (.mul (.lit 258) (.pow a 2)) (.mul (.pow y 3) (.mul p z))))
    (.neg (.mul (.mul (.lit 258) (.pow a 2)) (.mul (.pow y 2) (.mul (.pow d 2) f))))))))

noncomputable def block82_17 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let l : Term55 := .atom 4
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let c : Term55 := null82
  let f : Term55 := xSlot81 2
  let q : Term55 := z77 2
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.add (.mul (.mul (.lit 18) (.mul (.pow a 2) (.pow y 2))) (.mul d (.mul p q)))
    (.neg (.mul (.mul (.lit 516) (.pow a 2)) (.mul (.pow y 2) (.mul (.pow p 2) f)))))
    (.add (.neg (.mul (.mul (.lit 48) (.mul (.pow a 2) y)) (.mul d (.mul p c))))
    (.mul (.mul (.lit 508) (.mul a (.pow w 2))) (.mul (.mul (.pow x 2) (.pow d 2)) (.mul p e)))))
    (.add (.add (.mul (.mul (.lit 120) (.mul a (.pow w 2))) (.mul (.pow x 2) (.mul (.pow p 3) e)))
    (.mul (.mul (.lit 248) (.mul a (.pow w 2))) (.mul (.mul x y) (.mul (.pow d 3) e))))
    (.add (.mul (.mul (.mul (.lit 520) a) (.mul (.pow w 2) x)) (.mul (.mul y d) (.mul (.pow p 2) e)))
    (.add (.mul (.mul (.lit 116) (.mul a (.pow w 2))) (.mul (.mul (.pow y 2) (.pow d 2)) (.mul p e)))
    (.mul (.mul (.lit 1155) (.mul a w)) (.mul (.mul l (.pow x 2)) (.mul (.pow d 3) e)))))))

noncomputable def block82_18 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let l : Term55 := .atom 4
  let v : Term55 := .atom 8
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let z : Term55 := xSlot81 3
  let r : Term55 := z77 3
  let M : Term55 := xSlot81 4
  let N : Term55 := z77 4
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 861) a) (.mul w l)) (.mul (.mul (.pow x 2) d) (.mul (.pow p 2) e))))
    (.mul (.mul (.mul (.lit 360) a) (.mul w l)) (.mul (.mul x y) (.mul (.pow d 2) (.mul p e)))))
    (.add (.neg (.mul (.mul (.mul (.lit 648) a) (.mul w l)) (.mul (.mul x y) (.mul (.pow p 3) e))))
    (.mul (.mul (.lit 165) (.mul a w)) (.mul (.mul l (.pow y 2)) (.mul (.pow d 3) e)))))
    (.add (.add (.neg (.mul (.mul (.mul (.lit 843) a) (.mul w l)) (.mul (.mul (.pow y 2) d) (.mul (.pow p 2) e))))
    (.neg (.mul (.mul (.lit 6) (.mul a w)) (.mul v (.mul (.pow x 3) M)))))
    (.add (.neg (.mul (.mul (.lit 6) (.mul a w)) (.mul (.mul v (.pow x 2)) (.mul y N))))
    (.add (.neg (.mul (.mul (.lit 60) (.mul a w)) (.mul (.mul v (.pow x 2)) (.mul d z))))
    (.neg (.mul (.mul (.lit 24) (.mul a w)) (.mul (.mul v (.pow x 2)) (.mul p r))))))))

noncomputable def block82_19 : Term55 :=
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
  let N : Term55 := z77 4
  (.add (.add (.add (.neg (.mul (.mul (.lit 6) (.mul a w)) (.mul (.mul v x) (.mul (.pow y 2) M))))
    (.neg (.mul (.mul (.mul (.lit 36) a) (.mul w v)) (.mul (.mul x y) (.mul d r)))))
    (.add (.neg (.mul (.mul (.mul (.lit 36) a) (.mul w v)) (.mul (.mul x y) (.mul p z))))
    (.neg (.mul (.mul (.lit 108) (.mul a w)) (.mul (.mul v x) (.mul (.pow d 2) f))))))
    (.add (.add (.neg (.mul (.mul (.mul (.lit 108) a) (.mul w v)) (.mul (.mul x d) (.mul p q))))
    (.neg (.mul (.mul (.lit 6) (.mul a w)) (.mul v (.mul (.pow y 3) N)))))
    (.add (.neg (.mul (.mul (.lit 24) (.mul a w)) (.mul (.mul v (.pow y 2)) (.mul d z))))
    (.add (.neg (.mul (.mul (.lit 60) (.mul a w)) (.mul (.mul v (.pow y 2)) (.mul p r))))
    (.neg (.mul (.mul (.mul (.lit 108) a) (.mul w v)) (.mul (.mul y d) (.mul p f))))))))

noncomputable def block82_20 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let u : Term55 := .atom 7
  let v : Term55 := .atom 8
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let q : Term55 := z77 2
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.add (.neg (.mul (.mul (.lit 108) (.mul a w)) (.mul (.mul v y) (.mul (.pow p 2) q))))
    (.neg (.mul (.mul (.lit 189) (.mul a u)) (.mul (.pow x 2) (.mul (.pow d 3) e)))))
    (.add (.mul (.mul (.lit 99) (.mul a u)) (.mul (.mul (.pow x 2) d) (.mul (.pow p 2) e)))
    (.neg (.mul (.mul (.mul (.lit 72) a) (.mul u x)) (.mul (.mul y (.pow d 2)) (.mul p e))))))
    (.add (.add (.mul (.mul (.lit 72) (.mul a u)) (.mul (.mul x y) (.mul (.pow p 3) e)))
    (.neg (.mul (.mul (.lit 27) (.mul a u)) (.mul (.pow y 2) (.mul (.pow d 3) e)))))
    (.add (.mul (.mul (.lit 117) (.mul a u)) (.mul (.mul (.pow y 2) d) (.mul (.pow p 2) e)))
    (.add (.mul (.mul (.lit 2) a) (.mul (.pow x 3) (.mul (.pow d 3) e)))
    (.mul (.mul (.lit 1977) (.mul a (.pow x 3))) (.mul d (.mul (.pow p 2) e)))))))

noncomputable def block82_21 : Term55 :=
  let a : Term55 := .atom 2
  let w : Term55 := W74
  let v : Term55 := .atom 8
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let e : Term55 := .pow (.atom 0) 2
  (.add (.add (.add (.mul (.mul (.lit 2618) (.mul a (.pow x 2))) (.mul (.mul y (.pow d 2)) (.mul p e)))
    (.mul (.mul (.lit 1530) (.mul a (.pow x 2))) (.mul y (.mul (.pow p 3) e))))
    (.add (.mul (.mul (.lit 572) (.mul a x)) (.mul (.pow y 2) (.mul (.pow d 3) e)))
    (.mul (.mul (.lit 3552) (.mul a x)) (.mul (.mul (.pow y 2) d) (.mul (.pow p 2) e)))))
    (.add (.add (.mul (.mul (.lit 467) (.mul a (.pow y 3))) (.mul (.pow d 2) (.mul p e)))
    (.mul (.mul (.lit 384) a) (.mul (.pow y 3) (.mul (.pow p 3) e))))
    (.add (.mul (.mul (.lit 378) (.mul w v)) (.mul (.pow x 2) (.mul (.pow d 3) e)))
    (.add (.neg (.mul (.mul (.lit 198) (.mul w v)) (.mul (.mul (.pow x 2) d) (.mul (.pow p 2) e))))
    (.mul (.mul (.mul (.lit 144) w) (.mul v x)) (.mul (.mul y (.pow d 2)) (.mul p e)))))))

noncomputable def block82_22 : Term55 :=
  let w : Term55 := W74
  let v : Term55 := .atom 8
  let x : Term55 := xSlot81 0
  let y : Term55 := s73
  let d : Term55 := xSlot81 1
  let p : Term55 := z77 1
  let e : Term55 := .pow (.atom 0) 2
  (.add (.neg (.mul (.mul (.lit 144) (.mul w v)) (.mul (.mul x y) (.mul (.pow p 3) e))))
    (.add (.mul (.mul (.lit 54) (.mul w v)) (.mul (.pow y 2) (.mul (.pow d 3) e)))
    (.neg (.mul (.mul (.lit 234) (.mul w v)) (.mul (.mul (.pow y 2) d) (.mul (.pow p 2) e))))))

noncomputable def top82P0 : Term55 :=
  block82_0

noncomputable def rem82P0 : Term55 :=
  .sub (.mul (.mul (.lit 3) (.atom 2)) P81) (.mul (.pow (.atom 0) 4) top82P0)

noncomputable def top82P1 : Term55 :=
  block82_1

noncomputable def rem82P1 : Term55 :=
  .sub (.mul (.mul (.lit 3) (.atom 2)) P81.der) (.mul (.pow (.atom 0) 4) top82P1)

noncomputable def top82P2 : Term55 :=
  block82_2

noncomputable def rem82P2 : Term55 :=
  .sub (.mul (.mul (.lit 3) (.atom 2)) P81.der.der) (.mul (.pow (.atom 0) 4) top82P2)

noncomputable def top82H0 : Term55 :=
  (.add block82_3
    block82_4)

noncomputable def rem82H0 : Term55 :=
  .sub (.mul (.mul (.lit 3) (.atom 2)) H81) (.mul (.pow (.atom 0) 4) top82H0)

noncomputable def top82G0 : Term55 :=
  block82_5

noncomputable def rem82G0 : Term55 :=
  .sub (.mul (.mul (.lit 3) (.atom 2)) G81) (.mul (.pow (.atom 0) 4) top82G0)

noncomputable def top82G1 : Term55 :=
  block82_6

noncomputable def rem82G1 : Term55 :=
  .sub (.mul (.mul (.lit 3) (.atom 2)) G81.der) (.mul (.pow (.atom 0) 4) top82G1)

noncomputable def top82B0 : Term55 :=
  (.add (.add (.add (.add block82_7
    block82_8)
    (.add block82_9
    block82_10))
    (.add (.add block82_11
    block82_12)
    (.add block82_13
    block82_14)))
    (.add (.add (.add block82_15
    block82_16)
    (.add block82_17
    block82_18))
    (.add (.add block82_19
    block82_20)
    (.add block82_21
    block82_22))))

noncomputable def rem82B0 : Term55 :=
  .sub (.mul (.mul (.lit 6) (.pow (.atom 2) 3)) syn81) (.mul (.pow (.atom 0) 10) top82B0)

end QSR.Integration.Ord.AxisField.Lower
