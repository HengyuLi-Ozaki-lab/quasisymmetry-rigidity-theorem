import BoxTA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTA
open FaceZ





noncomputable def codeR : Term55 := (.add (.add (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.add (.sub (.add (.add (.mul (.mul (.mul (.mul (.atom 2) (.atom 3)) (.pow (.atom 0) 2)) (.atom 4)) (.pow (.atom 41) 2)) (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 43) 2))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 43)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 43)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 72) (.atom 2)) (.atom 43)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 43)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 44)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 44)) (.atom 42))) (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 53) 2))) (.mul (.mul (.mul (.mul (.lit 40) (.atom 2)) (.atom 53)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 53)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 0) 2)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 0) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 52) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 64) (.atom 2)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.mul (.lit 56) (.atom 2)) (.pow (.atom 41) 2)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 41)) (.pow (.atom 42) 3))) (.mul (.mul (.mul (.mul (.lit 2) (.atom 3)) (.pow (.atom 0) 2)) (.atom 8)) (.pow (.atom 41) 2)))
theorem checkR (q : Bool) :
    CommonTA.test q 4 (2+2*grad q) ((runCode codeR).plus lowerR.neg) = true := by
  cases q <;> decide +kernel

noncomputable def codeH : Term55 := (.sub (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.add (.add (.sub (.sub (.mul (.mul (.mul (.lit 8) (.atom 43)) (.atom 53)) (.atom 41)) (.mul (.mul (.mul (.lit 8) (.atom 43)) (.atom 53)) (.atom 42))) (.mul (.mul (.lit 4) (.atom 43)) (.atom 54))) (.mul (.mul (.mul (.lit 2) (.atom 43)) (.pow (.atom 0) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 18) (.atom 43)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 43)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 16) (.atom 43)) (.atom 52)) (.pow (.atom 42) 2))) (.mul (.mul (.lit 4) (.atom 44)) (.atom 53))) (.mul (.mul (.mul (.lit 10) (.atom 44)) (.atom 52)) (.atom 41))) (.mul (.mul (.lit 8) (.pow (.atom 53) 2)) (.atom 52))) (.mul (.mul (.atom 53) (.pow (.atom 0) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 2) (.atom 53)) (.pow (.atom 0) 2)) (.atom 42))) (.mul (.mul (.mul (.lit 6) (.atom 53)) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.atom 53)) (.pow (.atom 52) 2)) (.atom 42))) (.mul (.mul (.lit 24) (.atom 53)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.lit 46) (.atom 53)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.lit 14) (.atom 53)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.lit 4) (.atom 45)) (.atom 52))) (.mul (.atom 54) (.pow (.atom 0) 2))) (.mul (.mul (.lit 8) (.atom 54)) (.pow (.atom 52) 2))) (.mul (.mul (.lit 22) (.atom 54)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 26) (.atom 54)) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 8) (.atom 54)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 12) (.pow (.atom 0) 2)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 2)) (.atom 52)) (.pow (.atom 42) 2))) (.mul (.mul (.lit 4) (.atom 55)) (.atom 41))) (.mul (.mul (.lit 4) (.atom 55)) (.atom 42))) (.mul (.mul (.lit 6) (.pow (.atom 52) 3)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 52) 3)) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 56) (.atom 52)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.lit 16) (.atom 52)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.mul (.lit 18) (.atom 52)) (.pow (.atom 41) 2)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 4) (.atom 52)) (.atom 41)) (.pow (.atom 42) 3)))
theorem checkH (q : Bool) :
    CommonTA.test q 5 (3+2*grad q) ((runCode codeH).plus (shiftedH 3).neg) = true := by
  cases q <;> decide +kernel

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
