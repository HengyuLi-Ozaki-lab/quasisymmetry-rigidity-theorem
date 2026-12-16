import Low70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def rem70 : Term55 :=
  let a := Term55.atom 2
  let k := Term55.atom 0
  let x := k.inv.mul (.atom 17)
  let d := k.inv.mul (.atom 18)
  let f := k.inv.mul (.atom 19)
  let s := ((a.mul (.atom 3)).add ((a.mul (.atom 1)).pow 2)).add (a.mul (.atom 23))
  let w2 := a.mul (.atom 24)
  let w3 := a.mul (.atom 25)
  let p : Term55 :=
    .add (.add (.mul (.mul (.lit 8) (.add (x.pow 2) d)) (s.pow 2))
      (.mul (.mul (.mul (.lit 24) x) s) w2))
      (.add (.mul (.mul (.lit 4) s) w3) (.mul (.lit 4) (w2.pow 2)))
  let q : Term55 :=
    .mul (.lit 16) (.add (.sub (.mul (.lit 5) (x.pow 4))
      (.mul (.mul (.lit 7) (x.pow 2)) d)) (.add (x.mul f) (d.pow 2)))
  .sub (.mul (.mul (.lit 2) (a.pow 3)) originalP59)
    (.add (.mul (k.pow 4) p) (.mul (a.pow 2) q))

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 110000 in
theorem checkP70 : check70 4 4 2 (runCode rem70) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
