import Left55
import Weights56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

open Lower.Left
noncomputable def shift57 : Term55 :=
  let k : Term55 := .atom 0
  let k1 : Term55 := .atom 17
  let k2 : Term55 := .atom 18
  let j1 : Term55 := .atom 23
  let j2 : Term55 := .atom 24
  let j3 : Term55 := .atom 25
  let x := Term55.mul (.lit 2)
    (.add (.mul (.mul j1 k) k1) (.mul j2 (.pow k 2)))
  let y := Term55.add (.add
    (.sub (.mul (.mul (.mul (.lit 2) j1) k) k2) (.mul (.mul (.lit 2) j1) (.pow k1 2)))
    (.mul (.mul (.mul (.lit 2) j2) k) k1)) (.mul j3 (.pow k 2))
  .mul (.div (.mul (.mul (.lit 3) (.atom 2)) (.pow k 2)) (.lit 8))
    (.add (.mul x (.der L376)) (.mul y L376))

noncomputable def g57 : Term55 :=
  .mul (.mul (.lit 8) (.pow (.atom 0) 6)) (.sub left55 shift57)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem g57_vanish (rows : FieldRows h r) : read55 h r g57 = 0 := by
  have hp := (row2_0 h r).value.symm.trans (rows.1 ())
  have z : read55 h r shift57 = 0 := by
    let x : K := 2*(δ (j h)*k h*δ (k h)+δ^[2] (j h)*(k h)^2)
    let y : K := 2*δ (j h)*k h*δ^[2] (k h)-2*δ (j h)*δ (k h)^2+
      2*δ^[2] (j h)*k h*δ (k h)+δ^[3] (j h)*(k h)^2
    change 3*(fr h r).a*(k h)^2/8*(x*δ (read55 h r L376)+y*read55 h r L376) = 0
    rw [hp,map_zero,mul_zero,mul_zero,add_zero,mul_zero]
  change 8*(k h)^6*(read55 h r left55-read55 h r shift57) = 0
  rw [z,← projection_code,projection_zero h r rows,sub_zero,mul_zero]

end QSR.Integration.Ord.AxisField.Fast
