import LowW1k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
def mainHW1k : Term55 :=
  let a := Term55.atom 2
  let v := symV76
  let x := X74
  let slow := Term55.mul (.mul (.lit 6) (.pow v 2))
    (.add (.mul (.mul (.lit 13) v.der) W74)
      (.mul (.mul (.lit 5) (.pow v 2)) (.pow (.inv (.atom 0)) 2)))
  let fast := Term55.sub
    (.add (.add (.mul v.der.der x.der) (.mul (.mul (.lit 2) v.der.der) (.pow x 2)))
          (.add (.mul v.der.der.der x) (.mul (.mul (.mul (.lit 2) v.der) x.der) x)))
    (.add (.add (.mul v.der x.der.der) (.mul (.mul (.lit 2) v) (.pow x.der 2)))
          (.add (.mul (.mul (.mul (.lit 2) v) x.der.der) x) (.mul v x.der.der.der)))
  .sub slow (.mul (.mul (.lit 48) (.pow a 2)) fast)

def remHW1k : Term55 := .sub (.mul (.lit 6) HP74) mainHW1k

theorem certHW1k : checkW1k 6 5 1 (runCode remHW1k) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
