import LowW1k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
def pW1k : Term55 := .mul (.mul (.lit 2) (.pow (.atom 2) 3)) originalP59

def lW1k : Term55 :=
  let v := symV76
  let t := Term55.pow (.atom 0) 2
  let c := Term55.mul (.atom 2) (.atom 3)
  .add (.mul (.mul (.lit 112) v) W74)
    (.mul (.mul t X74) (.add (.mul (.lit 24) c) (.mul (.lit 28) (W74.pow 2))))

def jW1k : Term55 :=
  let v := symV76
  let t := Term55.pow (.atom 0) 2
  let c := Term55.mul (.atom 2) (.atom 3)
  .add (.add (.mul (.mul (.lit 78) v.der) W74)
    (.mul (.mul (.lit 69) (.pow v 2)) (.pow (.inv (.atom 0)) 2)))
    (.add (.mul (.mul (.mul (.lit 12) v) W74) X74)
      (.mul (.mul (.mul (.lit 24) t) (.add c (.pow W74 2))) X74.der))

def mainGW1k : Term55 :=
  let v := symV76
  let x := X74
  .mul (.mul (.mul (.lit 24) (.pow (.inv (.atom 0)) 2)) (.pow v 2))
    (.add (.sub (.sub (.mul (.lit 8) (.pow v.der 2))
      (.mul (.mul (.mul (.lit 6) v.der) v) x)) (.mul (.pow v 2) x.der))
      (.mul (.mul (.lit 4) (.pow v 2)) (.pow x 2)))

def remGW1k : Term55 :=
  .sub (.sub (.sub (.mul (.mul (.lit 24) (.pow (.atom 2) 5)) originalG59)
    (.mul lW1k pW1k.der)) (.mul jW1k pW1k)) mainGW1k

theorem certGW1k : checkW1k 6 6 0 (runCode remGW1k) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
