import Cost77
import Data74
import Data72
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def D77 : Term55 :=
  let a := Term55.atom 2
  let w := W74
  .sub (.add (.neg (.mul (.mul (.mul (.lit 7) a) (.atom 4)) w)) (.mul a (.atom 7)))
    (.mul (.mul (.lit 2) (.atom 8)) w)

noncomputable def rowG77 : Term55 :=
  let a := Term55.atom 2
  .sub (.mul (.mul (.lit 4) (a.pow 5)) combo72)
    (.mul (.mul (a.pow 3) D77) originalP59.der)

noncomputable def z77 (i : ℕ) : Term55 := .mul (.atom 2) (.atom (23+i))

noncomputable def faceP77 : Term55 :=
  .mul (.mul (.lit 2) (.pow (.atom 0) 4)) (.add (.mul s73 (z77 2)) (.pow (z77 1) 2))

noncomputable def faceD77 : Term55 :=
  .mul (.mul (.lit 2) (.pow (.atom 0) 4))
    (.add (.mul s73 (z77 3)) (.mul (.mul (.lit 3) (z77 1)) (z77 2)))

noncomputable def faceG77 : Term55 :=
  let k := Term55.atom 0
  let a := Term55.atom 2
  let p := z77 1
  let q := z77 2
  let r := z77 3
  .add (.mul (.mul (.mul (.lit 32) (k.pow 6)) (s73.pow 2)) (p.pow 2))
    (.mul (.mul (.mul (.lit 8) (a.pow 2)) (k.pow 2)) (.add (.mul p r) (q.pow 2)))

noncomputable def remP77 : Term55 :=
  .sub (.mul (.pow (.atom 2) 3) originalP59) faceP77
noncomputable def remD77 : Term55 :=
  .sub (.mul (.pow (.atom 2) 3) originalP59.der) faceD77
noncomputable def remG77 : Term55 := .sub rowG77 faceG77

end QSR.Integration.Ord.AxisField.Lower
