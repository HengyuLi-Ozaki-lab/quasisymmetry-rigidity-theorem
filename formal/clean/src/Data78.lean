import Cost78
import Data77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def kjet78 (i : ℕ) : Term55 := .mul (.inv (.atom 0)) (.atom (16+i))

noncomputable def coeff78 : Term55 := .mul (.lit 8) (.pow (.atom 2) 2)

noncomputable def faceP78 : Term55 :=
  .add faceP77 (.mul coeff78 (.add (.mul X74 (kjet78 3)) (.pow (kjet78 2) 2)))

noncomputable def faceD78 : Term55 :=
  .add faceD77 (.mul coeff78 (.add (.mul X74 (kjet78 4))
      (.mul (.mul (.lit 3) (kjet78 2)) (kjet78 3))))

noncomputable def faceH78 : Term55 :=
  let p := z77 1
  let q := z77 2
  let r := z77 3
  let y := Term55.add (.sub (.neg (.mul X74 r)) (.mul (kjet78 2) q)) (.mul (kjet78 3) p)
  .mul (.mul (.neg (.lit 2)) (.pow (.atom 0) 2)) (.add y (.mul (kjet78 4) s73))

noncomputable def faceG78 : Term55 :=
  let p := z77 1
  let q := z77 2
  let r := z77 3
  .add (.mul (.mul (.lit 2) (.pow (.atom 0) 4)) (.add (.mul p r) (.pow q 2)))
    (.mul coeff78 (.add (.mul (kjet78 2) (kjet78 4)) (.pow (kjet78 3) 2)))

noncomputable def remP78 : Term55 :=
  .sub (.mul (.pow (.atom 2) 3) originalP59) faceP78
noncomputable def remD78 : Term55 :=
  .sub (.mul (.pow (.atom 2) 3) originalP59.der) faceD78
noncomputable def remH78 : Term55 :=
  .sub (.mul (.atom 2) originalH59) faceH78
noncomputable def remG78 : Term55 :=
  .sub (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 3)) combo72) faceG78

end QSR.Integration.Ord.AxisField.Lower
