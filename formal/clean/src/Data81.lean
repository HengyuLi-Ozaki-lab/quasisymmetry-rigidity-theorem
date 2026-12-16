import Cost81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def P81 : Term55 := .mul (.pow (.atom 2) 3) originalP59
noncomputable def H81 : Term55 := .mul (.neg (.mul (.lit 2) (.pow (.atom 2) 2))) originalH59
noncomputable def G81 : Term55 := .mul (.mul (.pow (.atom 2) 3) (.pow (.atom 0) 2)) combo72

noncomputable def r81 : Term55 × Term55 :=
  let a := Term55.atom 2
  let k := Term55.atom 0
  (.mul (.mul (.lit 2) a) (.sub X74 W74),
   .sub (.mul (k.pow 2) s73) (.mul (a.pow 2) (.inv (k.pow 2))))

noncomputable def v81 (i : ℕ) : Term55 × Term55 :=
  (.mul (.mul (.lit 2) (.atom 2)) (kjet78 (i+1)), .mul (.pow (.atom 0) 2) (z77 i))

noncomputable def dot81 (x y : Term55 × Term55) : Term55 :=
  .add (.mul x.1 y.1) (.mul x.2 y.2)

noncomputable def wedge81 (x y : Term55 × Term55) : Term55 :=
  .sub (.mul x.1 y.2) (.mul x.2 y.1)

noncomputable def syn81 : Term55 :=
  let R := r81
  let V := v81 1
  let A := v81 2
  let J := v81 3
  let L := dot81 R V
  let c := wedge81 V R
  let q := Term55.add (dot81 R J) (dot81 V A)
  let u := Term55.sub (.sub (.mul (dot81 R R) G81.der) (.mul L P81.der.der)) (.mul c H81.der)
  let t := Term55.sub (.sub u (.mul (.mul (.lit 3) q) P81)) (.mul (.mul (.lit 3) (wedge81 A R)) H81)
  .add (.add t (.mul (.mul (.lit 6) L) G81)) (.mul (dot81 V V) P81.der)

end QSR.Integration.Ord.AxisField.Lower
