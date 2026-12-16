import FactsTT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTT
open FaceZ





open Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def lineW1 : Term55 := (.add (.atom 12) (.add (.atom 4) (.mul (.neg (.lit 2)) (.atom 11))))
noncomputable def facW1 : Term55 := (.div (.pow (.atom 2) 2) (.pow (.atom 0) 2))
theorem soundW1 : measure (dW PackT.Data.atom 1) lineW1 facW1 = true := by
  decide +kernel

theorem useW1 (f : Facts σ) : ev σ lineW1=0 :=
  certify f (f.W 1) soundW1

noncomputable def lineR1 : Term55 := (.add (.mul (.atom 11) (.add (.add (.neg (.lit 16)) (.mul (.lit 8) (.atom 11))) (.add (.mul (.neg (.lit 8)) (.atom 4)) (.mul (.lit 4) (.atom 1))))) (.add (.add (.mul (.neg (.lit 8)) (.atom 16)) (.add (.mul (.lit 2) (.mul (.atom 1) (.atom 12))) (.mul (.neg (.lit 2)) (.atom 3)))) (.add (.add (.mul (.lit 2) (.atom 12)) (.mul (.lit 14) (.atom 4))) (.add (.mul (.neg (.lit 2)) (.atom 6)) (.mul (.neg (.lit 2)) (.mul (.atom 1) (.atom 4)))))))
noncomputable def facR1 : Term55 := (.div (.pow (.atom 2) 3) (.pow (.atom 0) 4))
theorem soundR1 : measure (dR PackT.Data.atom 1) lineR1 facR1 = true := by
  decide +kernel

theorem useR1 (f : Facts σ) : ev σ lineR1=0 :=
  certify f (f.R 1) soundR1

noncomputable def lineH1 : Term55 := (.div (.add (.mul (.atom 4) (.add (.mul (.atom 1) (.add (.add (.mul (.neg (.lit 4)) (.atom 12)) (.lit 22)) (.add (.mul (.neg (.lit 12)) (.atom 11)) (.add (.mul (.neg (.lit 2)) (.atom 1)) (.mul (.lit 4) (.atom 4)))))) (.add (.mul (.atom 11) (.add (.neg (.lit 88)) (.add (.mul (.lit 16) (.atom 4)) (.mul (.neg (.lit 24)) (.atom 11))))) (.add (.add (.mul (.lit 52) (.atom 12)) (.add (.mul (.neg (.lit 24)) (.atom 16)) (.mul (.lit 18) (.atom 4)))) (.add (.mul (.neg (.lit 2)) (.atom 6)) (.add (.mul (.neg (.lit 6)) (.atom 3)) (.neg (.lit 56)))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.lit 48) (.add (.mul (.lit 32) (.atom 11)) (.mul (.neg (.lit 4)) (.atom 1))))) (.add (.add (.mul (.lit 48) (.atom 16)) (.add (.mul (.neg (.lit 48)) (.atom 12)) (.mul (.neg (.lit 32)) (.atom 1)))) (.add (.add (.mul (.lit 24) (.atom 3)) (.mul (.neg (.lit 8)) (.atom 6))) (.add (.mul (.lit 4) (.pow (.atom 1) 2)) (.lit 64)))))) (.add (.mul (.atom 12) (.add (.add (.neg (.lit 168)) (.mul (.lit 26) (.atom 1))) (.add (.mul (.lit 4) (.atom 3)) (.add (.mul (.neg (.lit 32)) (.atom 5)) (.mul (.lit 4) (.pow (.atom 1) 2)))))) (.add (.mul (.atom 1) (.add (.mul (.neg (.lit 8)) (.atom 16)) (.add (.mul (.neg (.lit 15)) (.atom 6)) (.mul (.neg (.lit 2)) (.atom 3))))) (.add (.add (.mul (.lit 24) (.atom 6)) (.mul (.lit 4) (.atom 7))) (.add (.mul (.lit 32) (.atom 16)) (.add (.mul (.lit 8) (.atom 20)) (.mul (.lit 8) (.atom 3))))))))) (.lit 8))
noncomputable def facH1 : Term55 := (.div (.mul (.neg (.lit 1)) (.pow (.atom 2) 5)) (.mul (.lit 12) (.pow (.atom 0) 6)))
theorem soundH1 : measure (dH PackT.Data.atom 1) lineH1 facH1 = true := by
  decide +kernel

theorem useH1 (f : Facts σ) : ev σ lineH1=0 :=
  certify f (f.H 1) soundH1

noncomputable def lineJ1 : Term55 := (.add (.mul (.atom 1) (.add (.mul (.atom 11) (.add (.neg (.lit 96)) (.add (.mul (.neg (.lit 36)) (.atom 11)) (.mul (.lit 36) (.atom 4))))) (.add (.add (.mul (.lit 42) (.atom 12)) (.add (.mul (.neg (.lit 18)) (.mul (.atom 1) (.atom 12))) (.mul (.lit 102) (.atom 4)))) (.add (.mul (.lit 36) (.atom 16)) (.add (.mul (.neg (.lit 18)) (.atom 3)) (.mul (.lit 9) (.atom 6))))))) (.add (.mul (.atom 4) (.add (.add (.neg (.lit 528)) (.mul (.neg (.lit 24)) (.atom 11))) (.add (.mul (.lit 126) (.atom 4)) (.add (.mul (.neg (.lit 90)) (.atom 3)) (.mul (.neg (.lit 72)) (.atom 12)))))) (.add (.mul (.atom 11) (.add (.lit 384) (.add (.mul (.lit 72) (.atom 3)) (.mul (.neg (.lit 192)) (.atom 11))))) (.add (.add (.mul (.neg (.lit 96)) (.atom 12)) (.mul (.lit 48) (.atom 16))) (.add (.mul (.neg (.lit 60)) (.atom 6)) (.add (.mul (.lit 144) (.atom 3)) (.mul (.lit 36) (.atom 7))))))))
noncomputable def facJ1 : Term55 := (.div (.mul (.neg (.lit 1)) (.pow (.atom 2) 4)) (.pow (.atom 0) 6))
theorem soundJ1 : measure (dJ PackT.Data.atom 1) lineJ1 facJ1 = true := by
  decide +kernel

theorem useJ1 (f : Facts σ) : ev σ lineJ1=0 :=
  certify f (f.J 1) soundJ1

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
