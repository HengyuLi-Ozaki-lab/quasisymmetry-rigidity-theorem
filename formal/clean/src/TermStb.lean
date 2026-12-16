import GradeStb

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StrongRead
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa

noncomputable def term : Term55 := (.add (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.sub (.sub (.mul (.mul (.mul (.lit 360) (.atom 1)) (.pow (.atom 2) 2)) (.atom 4)) (.mul (.mul (.mul (.lit 480) (.atom 1)) (.pow (.atom 2) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 48) (.atom 1)) (.atom 2)) (.atom 8))) (.mul (.mul (.mul (.lit 288) (.atom 16)) (.pow (.atom 2) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 384) (.atom 16)) (.pow (.atom 2) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 192) (.atom 16)) (.atom 2)) (.atom 8))) (.mul (.mul (.mul (.lit 480) (.atom 29)) (.pow (.atom 2) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 192) (.atom 29)) (.atom 2)) (.atom 8))) (.mul (.mul (.mul (.lit 96) (.atom 30)) (.pow (.atom 2) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 192) (.atom 30)) (.pow (.atom 2) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 144) (.atom 5)) (.pow (.atom 2) 3)) (.atom 3))) (.mul (.mul (.mul (.lit 48) (.atom 5)) (.pow (.atom 2) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.lit 384) (.atom 32)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 384) (.atom 33)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 192) (.atom 36)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.atom 3)) (.atom 4)) (.atom 6))) (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 3)) (.atom 3)) (.atom 4))) (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 3)) (.atom 3)) (.atom 52))) (.mul (.mul (.lit 576) (.pow (.atom 2) 3)) (.atom 12))) (.mul (.mul (.lit 1536) (.pow (.atom 2) 3)) (.atom 9))) (.mul (.mul (.lit 1824) (.pow (.atom 2) 3)) (.atom 6))) (.mul (.lit 1248) (.pow (.atom 2) 3))) (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 4)) (.atom 8))) (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 2)) (.atom 3)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 4) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 576) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.atom 3)) (.atom 11))) (.mul (.mul (.mul (.lit 240) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 7) 2))) (.mul (.mul (.mul (.lit 480) (.pow (.atom 2) 2)) (.atom 3)) (.atom 8))) (.mul (.mul (.mul (.lit 576) (.pow (.atom 2) 2)) (.atom 13)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 480) (.pow (.atom 2) 2)) (.atom 4)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 1728) (.pow (.atom 2) 2)) (.atom 10)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 2)) (.atom 6)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 1296) (.pow (.atom 2) 2)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 576) (.pow (.atom 2) 2)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 192) (.atom 2)) (.pow (.atom 3) 2)) (.pow (.atom 8) 2))) (.mul (.mul (.mul (.mul (.lit 576) (.atom 2)) (.atom 3)) (.atom 15)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 192) (.atom 2)) (.atom 3)) (.atom 4)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 864) (.atom 2)) (.atom 3)) (.atom 7)) (.atom 8)) (.atom 41))) (.mul (.mul (.mul (.lit 384) (.atom 2)) (.atom 14)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 1536) (.atom 2)) (.atom 11)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 576) (.atom 2)) (.atom 6)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 48) (.atom 2)) (.pow (.atom 7) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 192) (.atom 2)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 384) (.atom 3)) (.pow (.atom 8) 2)) (.pow (.atom 41) 2)))

theorem tested : level
    ((runCode (.mul (.pow (.atom 0) 4) term)).plus (runCode (remap refined first)).neg)
     = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.StrongRead
