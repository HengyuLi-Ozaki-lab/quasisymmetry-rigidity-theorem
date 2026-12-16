import CoordsGi
import RawRGi

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 970000000
set_option maxRecDepth 260000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {w : ResidueField O}

noncomputable def scaleR : Term55 := (.mul (.atom 0) (.pow (.atom 2) 2))
noncomputable def denR : ℕ := 9
noncomputable def unitR : Expr68 := (.add (.add (.neg (.lit 108)) (.mul (.lit 36) (.atom 6))) (.add (.mul (.lit 54) (.pow (.atom 4) 2)) (.add (.mul (.atom 0) (.add (.add (.add (.lit 7140) (.mul (.neg (.lit 144)) (.atom 1))) (.add (.mul (.lit 18) (.atom 2)) (.add (.mul (.atom 5) (.add (.mul (.atom 5) (.add (.mul (.neg (.lit 252)) (.atom 1)) (.add (.mul (.lit 504) (.mul (.atom 1) (.pow (.atom 4) 2))) (.mul (.mul (.neg (.lit 72)) (.atom 1)) (.mul (.atom 5) (.atom 4)))))) (.mul (.atom 4) (.add (.mul (.lit 288) (.atom 1)) (.mul (.neg (.lit 576)) (.mul (.atom 1) (.pow (.atom 4) 2))))))) (.mul (.atom 6) (.add (.add (.mul (.lit 288) (.atom 1)) (.mul (.atom 5) (.add (.mul (.neg (.lit 648)) (.mul (.atom 1) (.atom 4))) (.mul (.lit 288) (.mul (.atom 1) (.atom 5)))))) (.add (.mul (.neg (.lit 144)) (.mul (.atom 1) (.atom 6))) (.mul (.lit 72) (.mul (.atom 1) (.pow (.atom 4) 2))))))))) (.add (.add (.mul (.atom 7) (.add (.mul (.neg (.lit 144)) (.mul (.atom 1) (.atom 5))) (.mul (.lit 144) (.mul (.atom 1) (.atom 4))))) (.add (.mul (.atom 10) (.add (.add (.lit 336) (.mul (.lit 1680) (.pow (.atom 4) 2))) (.add (.mul (.atom 10) (.add (.neg (.lit 36)) (.add (.mul (.neg (.lit 72)) (.pow (.atom 4) 2)) (.mul (.lit 72) (.mul (.atom 5) (.atom 4)))))) (.mul (.neg (.lit 1680)) (.mul (.atom 5) (.atom 4)))))) (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 4200)) (.atom 4)) (.mul (.lit 144) (.atom 11))) (.add (.mul (.lit 3360) (.atom 5)) (.mul (.atom 10) (.add (.mul (.neg (.lit 288)) (.atom 5)) (.mul (.lit 360) (.atom 4))))))))) (.add (.mul (.atom 12) (.add (.neg (.lit 1680)) (.mul (.lit 144) (.atom 10)))) (.add (.mul (.atom 0) (.add (.add (.add (.mul (.neg (.lit 7986)) (.atom 1)) (.mul (.atom 5) (.add (.mul (.neg (.lit 840)) (.mul (.atom 1) (.atom 5))) (.mul (.lit 10080) (.mul (.atom 1) (.atom 4)))))) (.add (.mul (.atom 10) (.add (.add (.neg (.lit 39200)) (.add (.mul (.lit 720) (.atom 1)) (.mul (.atom 5) (.add (.mul (.neg (.lit 1152)) (.mul (.atom 1) (.atom 4))) (.mul (.lit 216) (.mul (.atom 1) (.atom 5))))))) (.add (.mul (.atom 10) (.add (.lit 5880) (.mul (.neg (.lit 216)) (.atom 10)))) (.add (.mul (.neg (.lit 360)) (.mul (.atom 1) (.atom 6))) (.mul (.neg (.lit 144)) (.mul (.atom 1) (.pow (.atom 4) 2))))))) (.mul (.atom 11) (.add (.mul (.neg (.lit 144)) (.mul (.atom 1) (.atom 4))) (.mul (.lit 648) (.mul (.atom 1) (.atom 5))))))) (.add (.add (.mul (.atom 0) (.add (.add (.mul (.neg (.lit 78400)) (.atom 1)) (.add (.mul (.neg (.lit 396)) (.pow (.atom 1) 2)) (.mul (.atom 5) (.add (.mul (.lit 288) (.mul (.atom 4) (.pow (.atom 1) 2))) (.mul (.lit 936) (.mul (.atom 5) (.pow (.atom 1) 2))))))) (.add (.add (.mul (.atom 10) (.add (.mul (.lit 8400) (.atom 1)) (.mul (.neg (.lit 216)) (.mul (.atom 1) (.atom 10))))) (.mul (.atom 0) (.add (.mul (.neg (.lit 6720)) (.pow (.atom 1) 2)) (.add (.mul (.neg (.lit 144)) (.mul (.atom 0) (.pow (.atom 1) 3))) (.mul (.lit 432) (.mul (.atom 10) (.pow (.atom 1) 2))))))) (.add (.mul (.lit 72) (.mul (.atom 6) (.pow (.atom 1) 2))) (.mul (.lit 144) (.mul (.pow (.atom 1) 2) (.pow (.atom 4) 2))))))) (.mul (.neg (.lit 144)) (.mul (.atom 1) (.atom 12)))) (.add (.mul (.lit 3360) (.mul (.atom 1) (.pow (.atom 4) 2))) (.mul (.lit 4200) (.mul (.atom 1) (.atom 6))))))) (.mul (.lit 252) (.mul (.atom 1) (.pow (.atom 4) 2)))))))) (.mul (.lit 108) (.mul (.atom 5) (.atom 4))))))
theorem validR : FastGg.check row10R unitR actualJet unitJet denR scaleR (.lit 0) (.lit 0)=true :=
  by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.FastGi
