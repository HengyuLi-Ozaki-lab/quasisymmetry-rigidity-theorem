import UnderAB
import ReadAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace Equal0v
open FaceZ




noncomputable def codeR : Term55 := (.add (.sub (.add (.sub (.add (.add (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.mul (.mul (.lit 16) (.atom 2)) (.pow (.div (.atom 53) (.atom 0)) 2))) (.mul (.mul (.mul (.mul (.lit 40) (.atom 2)) (.div (.atom 53) (.atom 0))) (.div (.atom 52) (.atom 0))) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 32) (.atom 2)) (.div (.atom 53) (.atom 0))) (.div (.atom 52) (.atom 0))) (.atom 42))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.div (.atom 54) (.atom 0))) (.div (.atom 52) (.atom 0)))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.atom 41)) (.atom 42)))
noncomputable def rawR : Term55 := (.add downR (.mul (.pow (.atom 0) 2) codeR))

theorem testR : SmallAB.test 1 2 2 ((runCode rawR).plus lowerR.neg) = true := by decide +kernel

noncomputable def codeH : Term55 := (.add (.sub (.add (.sub (.sub (.sub (.sub (.add (.sub (.add (.add (.sub (.add (.add (.mul (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.atom 3)) (.pow (.div (.atom 52) (.atom 0)) 3)) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.div (.atom 52) (.atom 0)))) (.mul (.mul (.lit 2) (.atom 43)) (.div (.atom 52) (.atom 0)))) (.mul (.mul (.lit 8) (.pow (.div (.atom 53) (.atom 0)) 2)) (.div (.atom 52) (.atom 0)))) (.mul (.mul (.mul (.lit 6) (.div (.atom 53) (.atom 0))) (.pow (.div (.atom 52) (.atom 0)) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.div (.atom 53) (.atom 0))) (.pow (.div (.atom 52) (.atom 0)) 2)) (.atom 42))) (.mul (.div (.atom 53) (.atom 0)) (.atom 41))) (.mul (.mul (.lit 2) (.div (.atom 53) (.atom 0))) (.atom 42))) (.mul (.mul (.lit 8) (.div (.atom 54) (.atom 0))) (.pow (.div (.atom 52) (.atom 0)) 2))) (.div (.atom 54) (.atom 0))) (.mul (.mul (.lit 6) (.pow (.div (.atom 52) (.atom 0)) 3)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.pow (.div (.atom 52) (.atom 0)) 3)) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 6) (.div (.atom 52) (.atom 0))) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 12) (.div (.atom 52) (.atom 0))) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 8) (.div (.atom 52) (.atom 0))) (.pow (.atom 42) 2)))
noncomputable def rawH : Term55 := (.mul (.pow (.atom 0) 3) codeH)

theorem testH : SmallAB.test 1 3 3 ((runCode rawH).plus (shiftedH 3).neg) = true := by decide +kernel

noncomputable def codeJ : Term55 := (.sub (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.sub (.mul (.mul (.mul (.mul (.neg (.lit 48)) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.atom 4)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.atom 3)) (.atom 6)) (.pow (.div (.atom 52) (.atom 0)) 2))) (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.atom 3)) (.pow (.div (.atom 52) (.atom 0)) 4))) (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.atom 3)) (.pow (.div (.atom 52) (.atom 0)) 2))) (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 8)) (.pow (.div (.atom 52) (.atom 0)) 2))) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.atom 3)) (.div (.atom 53) (.atom 0))) (.atom 4)) (.div (.atom 52) (.atom 0))) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 432) (.pow (.atom 2) 2)) (.atom 3)) (.div (.atom 53) (.atom 0))) (.atom 7)) (.div (.atom 52) (.atom 0)))) (.mul (.mul (.mul (.mul (.mul (.lit 84) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 396) (.pow (.atom 2) 2)) (.atom 3)) (.atom 7)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.div (.atom 52) (.atom 0)) 4))) (.mul (.mul (.mul (.lit 576) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.div (.atom 52) (.atom 0)) 2))) (.mul (.mul (.mul (.lit 3072) (.pow (.atom 2) 2)) (.pow (.div (.atom 53) (.atom 0)) 2)) (.pow (.div (.atom 52) (.atom 0)) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 576) (.pow (.atom 2) 2)) (.div (.atom 53) (.atom 0))) (.atom 6)) (.div (.atom 52) (.atom 0))) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 1440) (.pow (.atom 2) 2)) (.div (.atom 53) (.atom 0))) (.pow (.div (.atom 52) (.atom 0)) 3)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 2304) (.pow (.atom 2) 2)) (.div (.atom 53) (.atom 0))) (.pow (.div (.atom 52) (.atom 0)) 3)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 336) (.pow (.atom 2) 2)) (.div (.atom 53) (.atom 0))) (.div (.atom 52) (.atom 0))) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 480) (.pow (.atom 2) 2)) (.div (.atom 53) (.atom 0))) (.div (.atom 52) (.atom 0))) (.atom 42))) (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.div (.atom 54) (.atom 0))) (.div (.atom 52) (.atom 0)))) (.mul (.mul (.mul (.mul (.lit 336) (.pow (.atom 2) 2)) (.atom 6)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 1104) (.pow (.atom 2) 2)) (.pow (.div (.atom 52) (.atom 0)) 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 2112) (.pow (.atom 2) 2)) (.pow (.div (.atom 52) (.atom 0)) 4)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 1536) (.pow (.atom 2) 2)) (.pow (.div (.atom 52) (.atom 0)) 4)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 672) (.pow (.atom 2) 2)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 1824) (.pow (.atom 2) 2)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 2)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 288) (.atom 2)) (.atom 3)) (.div (.atom 53) (.atom 0))) (.atom 8)) (.div (.atom 52) (.atom 0))) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 168) (.atom 2)) (.atom 3)) (.atom 8)) (.pow (.div (.atom 52) (.atom 0)) 2)) (.pow (.atom 41) 2)))
noncomputable def rawJ : Term55 := (.add SmallAB.topAB (.mul (.pow (.atom 0) 2) codeJ))

theorem testJ : SmallAB.test 1 2 2 ((runCode rawJ).plus SmallAB.sweep.neg) = true := by decide +kernel

end Equal0v
end QSR.Integration.Ord.AxisField.Lower
