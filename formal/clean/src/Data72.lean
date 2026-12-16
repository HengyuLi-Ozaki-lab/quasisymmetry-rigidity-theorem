import Cost72
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000


noncomputable def principalC72 : Term55 :=
  (.mul (.mul (.mul (.mul (.lit 2) (.inv (.atom 0))) (.atom 1)) (.inv (.atom 2))) (.atom 17))

noncomputable def principalD72 : Term55 :=
  (.add (.add (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.pow (.atom 1) 3)) (.atom 2))
   (.add (.div (.mul (.mul (.mul (.lit 13) (.pow (.atom 0) 2)) (.atom 1)) (.atom 3)) (.lit 2))
   (.div (.mul (.mul (.mul (.lit 7) (.atom 0)) (.pow (.atom 1) 2)) (.atom 17)) (.lit 3))))
   (.add (.mul (.mul (.mul (.mul (.lit 2) (.atom 0)) (.inv (.atom 2))) (.atom 3)) (.atom 17))
   (.add (.mul (.mul (.mul (.mul (.lit 1) (.inv (.atom 0))) (.inv (.atom 2))) (.atom 4)) (.atom 17))
   (.div (.mul (.mul (.mul (.lit 28) (.pow (.atom 0) 2)) (.atom 1)) (.atom 23)) (.lit 3)))))

noncomputable def principalY72 : Term55 :=
  (.add (.add (.add (.div (.mul (.mul (.mul (.lit 11) (.pow (.atom 0) 2)) (.pow (.atom 1) 4)) (.pow (.atom 2) 2)) (.lit 4))
   (.add (.mul (.mul (.mul (.mul (.lit 9) (.pow (.atom 0) 2)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 3))
   (.div (.mul (.mul (.lit 25) (.pow (.atom 0) 2)) (.pow (.atom 3) 2)) (.lit 4))))
   (.add (.add (.mul (.mul (.mul (.mul (.lit 8) (.atom 0)) (.pow (.atom 1) 3)) (.atom 2)) (.atom 17))
   (.mul (.mul (.mul (.mul (.lit 8) (.atom 0)) (.atom 1)) (.atom 3)) (.atom 17)))
   (.add (.neg (.mul (.mul (.lit 2) (.pow (.atom 1) 2)) (.pow (.atom 17) 2)))
   (.neg (.mul (.mul (.mul (.lit 2) (.inv (.atom 2))) (.atom 3)) (.pow (.atom 17) 2))))))
   (.add (.add (.mul (.mul (.mul (.lit 2) (.atom 0)) (.pow (.atom 1) 2)) (.atom 18))
   (.add (.mul (.mul (.mul (.mul (.lit 2) (.atom 0)) (.inv (.atom 2))) (.atom 3)) (.atom 18))
   (.div (.mul (.mul (.mul (.mul (.lit 103) (.pow (.atom 0) 2)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 23)) (.lit 6))))
   (.add (.add (.div (.mul (.mul (.mul (.lit 55) (.pow (.atom 0) 2)) (.atom 3)) (.atom 23)) (.lit 6))
   (.mul (.mul (.mul (.mul (.lit 12) (.atom 0)) (.atom 1)) (.atom 17)) (.atom 23)))
   (.add (.div (.mul (.mul (.lit 23) (.pow (.atom 0) 2)) (.pow (.atom 23) 2)) (.lit 4))
   (.div (.mul (.mul (.mul (.lit 13) (.pow (.atom 0) 2)) (.atom 1)) (.atom 24)) (.lit 2))))))


noncomputable def combo72 : Term55 :=
  .sub (.add originalG59 (.mul principalC72 originalH59))
    (.add (.mul principalD72 (.der originalP59)) (.mul principalY72 originalP59))

noncomputable def target72 : Term55 :=
  let k := Term55.atom 0
  let a := Term55.atom 2
  let x := k.inv.mul (.atom 17)
  let y := k.inv.mul (.atom 18)
  let s := ((a.mul (.atom 3)).add ((a.mul (.atom 1)).pow 2)).add (a.mul (.atom 23))
  let z := a.mul (.atom 24)
  let coeff := Term55.mul (.mul (.pow k 6) (.pow s 2)) (.inv (.pow a 5))
  let v : Term55 := .add (.add (.mul (.sub (.mul (.lit 25) (.pow x 2)) y) (.pow s 2))
     (.mul (.mul (.mul (.lit 26) x) s) z)) (.mul (.lit 8) (.pow z 2))
  .mul coeff v

end QSR.Integration.Ord.AxisField.Lower
