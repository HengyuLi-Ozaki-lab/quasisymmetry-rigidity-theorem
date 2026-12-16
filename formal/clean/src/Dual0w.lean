import Rows0w

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


noncomputable def up : Term55 := (.sub (.sub (.sub (.add (.add (.sub (.mul (.mul (.mul (.mul (.neg (.lit 192)) (.pow (.atom 2) 3)) (.atom 3)) (.pow (.atom 52) 3)) (.atom 41)) (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.pow (.atom 53) 2)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 52) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 2)) (.pow (.atom 52) 3)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 2)) (.pow (.atom 52) 3)) (.pow (.atom 41) 2)) (.atom 42)))
noncomputable def down : Term55 := (.sub (.add (.sub (.add (.sub (.sub (.mul (.mul (.mul (.mul (.neg (.lit 96)) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 52) 2)) (.atom 41)) (.mul (.mul (.mul (.lit 384) (.atom 2)) (.pow (.atom 53) 2)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 960) (.atom 2)) (.atom 53)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 768) (.atom 2)) (.atom 53)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 384) (.atom 2)) (.atom 54)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 192) (.atom 2)) (.pow (.atom 52) 2)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 192) (.atom 2)) (.pow (.atom 52) 2)) (.pow (.atom 41) 2)) (.atom 42)))
noncomputable def dual : PackT.Data :=
  (fourth.plus ((runCode up).mul (raw 4))).plus ((runCode down).mul (shiftedH 3))

theorem dualCorrect (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 dual := by
  have z := ((fourthCorrect r rows).plus ((runCode_spec h r up).mul (rawCorrect r rows 4))).plus
    ((runCode_spec h r down).mul (correctShift r rows 3))
  simp only [mul_zero,add_zero] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.Fast0w
