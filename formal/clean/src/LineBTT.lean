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

noncomputable def lineW2 : Term55 := (.add (.add (.mul (.neg (.lit 2)) (.mul (.atom 12) (.atom 16))) (.pow (.atom 12) 2)) (.add (.mul (.neg (.lit 2)) (.atom 20)) (.mul (.neg (.lit 1)) (.atom 6))))
noncomputable def facW2 : Term55 := (.div (.pow (.atom 2) 4) (.pow (.atom 0) 2))
theorem soundW2 : measure (dW PackT.Data.atom 2) lineW2 facW2 = true := by
  decide +kernel

theorem useW2 (f : Facts σ) : ev σ lineW2=0 :=
  certify f (f.W 2) soundW2

noncomputable def lineR2 : Term55 := (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 24)) (.atom 11)) (.mul (.lit 12) (.atom 12))) (.add (.mul (.lit 28) (.atom 4)) (.mul (.neg (.lit 8)) (.atom 16))))) (.add (.mul (.atom 4) (.add (.mul (.neg (.lit 8)) (.atom 4)) (.add (.mul (.neg (.lit 12)) (.atom 12)) (.mul (.lit 8) (.atom 16))))) (.add (.mul (.lit 6) (.atom 6)) (.mul (.lit 24) (.atom 20)))))) (.add (.mul (.atom 6) (.add (.add (.neg (.lit 16)) (.mul (.neg (.lit 1)) (.atom 4))) (.add (.mul (.lit 3) (.atom 1)) (.add (.mul (.lit 14) (.atom 16)) (.mul (.neg (.lit 3)) (.atom 12)))))) (.add (.mul (.atom 20) (.add (.neg (.lit 16)) (.add (.mul (.neg (.lit 12)) (.atom 4)) (.mul (.lit 4) (.atom 1))))) (.add (.mul (.atom 12) (.add (.mul (.atom 1) (.atom 12)) (.add (.mul (.lit 4) (.atom 12)) (.mul (.neg (.lit 12)) (.atom 16))))) (.add (.add (.mul (.neg (.lit 4)) (.atom 17)) (.mul (.lit 8) (.pow (.atom 16) 2))) (.add (.mul (.lit 2) (.mul (.atom 1) (.atom 13))) (.mul (.lit 2) (.atom 13))))))))
noncomputable def facR2 : Term55 := (.div (.pow (.atom 2) 5) (.pow (.atom 0) 4))
theorem soundR2 : measure (dR PackT.Data.atom 2) lineR2 facR2 = true := by
  decide +kernel

theorem useR2 (f : Facts σ) : ev σ lineR2=0 :=
  certify f (f.R 2) soundR2

noncomputable def lineH2 : Term55 := (.div (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 192)) (.atom 11)) (.add (.lit 288) (.mul (.lit 288) (.atom 4)))) (.add (.mul (.neg (.lit 72)) (.atom 1)) (.add (.mul (.lit 336) (.atom 12)) (.mul (.lit 96) (.atom 16)))))) (.add (.mul (.atom 4) (.add (.add (.mul (.neg (.lit 192)) (.atom 4)) (.mul (.neg (.lit 168)) (.atom 12))) (.add (.neg (.lit 336)) (.add (.mul (.lit 84) (.atom 1)) (.mul (.neg (.lit 48)) (.atom 16)))))) (.add (.add (.mul (.lit 816) (.atom 20)) (.add (.mul (.neg (.lit 2936)) (.atom 6)) (.mul (.neg (.lit 144)) (.atom 12)))) (.add (.mul (.lit 36) (.mul (.atom 1) (.atom 12))) (.add (.mul (.lit 96) (.atom 16)) (.mul (.neg (.lit 24)) (.mul (.atom 1) (.atom 16))))))))) (.add (.mul (.atom 4) (.add (.mul (.atom 4) (.add (.add (.mul (.lit 48) (.atom 4)) (.mul (.lit 72) (.atom 12))) (.add (.lit 96) (.add (.mul (.neg (.lit 24)) (.atom 1)) (.mul (.neg (.lit 48)) (.atom 16)))))) (.add (.add (.mul (.lit 4064) (.atom 6)) (.add (.mul (.neg (.lit 384)) (.atom 20)) (.mul (.lit 144) (.atom 12)))) (.add (.mul (.neg (.lit 36)) (.mul (.atom 1) (.atom 12))) (.add (.mul (.neg (.lit 96)) (.atom 16)) (.mul (.lit 24) (.mul (.atom 1) (.atom 16)))))))) (.add (.mul (.atom 6) (.add (.add (.neg (.lit 200)) (.mul (.neg (.lit 408)) (.atom 16))) (.add (.mul (.lit 170) (.atom 1)) (.mul (.lit 1836) (.atom 12))))) (.add (.add (.mul (.lit 192) (.atom 17)) (.add (.mul (.neg (.lit 96)) (.pow (.atom 16) 2)) (.mul (.neg (.lit 144)) (.atom 13)))) (.add (.mul (.neg (.lit 144)) (.pow (.atom 12) 2)) (.add (.mul (.lit 192) (.atom 20)) (.mul (.lit 288) (.mul (.atom 12) (.atom 16)))))))))) (.add (.mul (.atom 1) (.add (.mul (.atom 6) (.add (.add (.neg (.lit 132)) (.mul (.neg (.lit 121)) (.atom 4))) (.add (.mul (.lit 6) (.atom 1)) (.add (.mul (.lit 198) (.atom 16)) (.mul (.neg (.lit 221)) (.atom 12)))))) (.add (.mul (.atom 12) (.add (.mul (.atom 12) (.add (.lit 48) (.add (.mul (.neg (.lit 6)) (.atom 4)) (.mul (.lit 6) (.atom 1))))) (.mul (.neg (.lit 36)) (.atom 16)))) (.add (.mul (.atom 13) (.add (.lit 78) (.add (.mul (.neg (.lit 12)) (.atom 4)) (.mul (.lit 12) (.atom 1))))) (.add (.mul (.atom 20) (.add (.neg (.lit 96)) (.add (.mul (.lit 12) (.atom 1)) (.mul (.neg (.lit 48)) (.atom 4))))) (.add (.mul (.neg (.lit 12)) (.atom 17)) (.mul (.lit 24) (.pow (.atom 16) 2)))))))) (.add (.mul (.atom 6) (.add (.mul (.atom 4) (.add (.add (.lit 130) (.mul (.neg (.lit 1554)) (.atom 12))) (.add (.mul (.neg (.lit 1296)) (.atom 4)) (.mul (.lit 396) (.atom 16))))) (.add (.add (.mul (.lit 520) (.atom 12)) (.add (.lit 432) (.mul (.neg (.lit 328)) (.atom 16)))) (.add (.add (.mul (.lit 14) (.atom 3)) (.mul (.lit 48) (.atom 5))) (.add (.mul (.neg (.lit 214)) (.atom 6)) (.mul (.neg (.lit 396)) (.atom 20))))))) (.add (.mul (.atom 4) (.add (.add (.mul (.lit 156) (.atom 13)) (.add (.mul (.lit 102) (.pow (.atom 12) 2)) (.mul (.neg (.lit 144)) (.atom 17)))) (.add (.add (.mul (.neg (.lit 48)) (.pow (.atom 16) 2)) (.mul (.neg (.lit 216)) (.atom 20))) (.add (.mul (.neg (.lit 96)) (.mul (.atom 12) (.atom 16))) (.mul (.lit 72) (.mul (.atom 4) (.atom 20))))))) (.add (.mul (.atom 12) (.add (.mul (.atom 12) (.add (.neg (.lit 288)) (.add (.mul (.lit 6) (.atom 3)) (.mul (.neg (.lit 48)) (.atom 5))))) (.add (.mul (.neg (.lit 168)) (.atom 20)) (.mul (.lit 144) (.atom 16))))) (.add (.mul (.atom 20) (.add (.mul (.lit 336) (.atom 16)) (.add (.mul (.lit 72) (.atom 3)) (.lit 192)))) (.add (.mul (.atom 13) (.add (.neg (.lit 504)) (.add (.mul (.lit 12) (.atom 3)) (.mul (.neg (.lit 96)) (.atom 5))))) (.add (.mul (.lit 48) (.atom 17)) (.add (.mul (.neg (.lit 96)) (.pow (.atom 16) 2)) (.mul (.lit 96) (.atom 21))))))))))) (.lit 24))
noncomputable def facH2 : Term55 := (.div (.mul (.neg (.lit 1)) (.pow (.atom 2) 7)) (.mul (.lit 12) (.pow (.atom 0) 6)))
theorem soundH2 : measure (dH PackT.Data.atom 2) lineH2 facH2 = true := by
  decide +kernel

theorem useH2 (f : Facts σ) : ev σ lineH2=0 :=
  certify f (f.H 2) soundH2

noncomputable def lineJ2 : Term55 := (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.add (.lit 1824) (.mul (.lit 240) (.atom 4))) (.add (.mul (.neg (.lit 408)) (.atom 1)) (.mul (.neg (.lit 528)) (.atom 11))))) (.add (.mul (.atom 4) (.add (.neg (.lit 1320)) (.add (.mul (.lit 360) (.atom 4)) (.mul (.lit 60) (.atom 1))))) (.add (.add (.mul (.neg (.lit 176)) (.atom 6)) (.mul (.lit 1056) (.atom 16))) (.add (.mul (.lit 360) (.atom 3)) (.add (.mul (.neg (.lit 432)) (.atom 12)) (.mul (.neg (.lit 168)) (.mul (.atom 1) (.atom 12))))))))) (.add (.mul (.atom 1) (.add (.mul (.atom 12) (.add (.lit 384) (.add (.mul (.neg (.lit 96)) (.atom 4)) (.mul (.lit 24) (.atom 1))))) (.add (.mul (.neg (.lit 494)) (.atom 6)) (.add (.mul (.neg (.lit 216)) (.atom 20)) (.mul (.lit 72) (.pow (.atom 4) 2)))))) (.add (.mul (.atom 4) (.add (.mul (.neg (.lit 432)) (.atom 4)) (.add (.mul (.lit 380) (.atom 6)) (.mul (.lit 192) (.atom 16))))) (.add (.mul (.atom 12) (.add (.neg (.lit 1920)) (.add (.mul (.lit 120) (.atom 3)) (.mul (.neg (.lit 384)) (.atom 5))))) (.add (.mul (.neg (.lit 792)) (.atom 6)) (.add (.mul (.neg (.lit 528)) (.atom 20)) (.mul (.neg (.lit 48)) (.mul (.atom 3) (.atom 16)))))))))) (.add (.mul (.atom 4) (.add (.mul (.atom 12) (.add (.add (.mul (.neg (.lit 36)) (.atom 12)) (.add (.mul (.lit 150) (.atom 4)) (.mul (.lit 192) (.atom 5)))) (.add (.add (.lit 960) (.mul (.neg (.lit 192)) (.atom 1))) (.add (.mul (.neg (.lit 12)) (.pow (.atom 1) 2)) (.mul (.neg (.lit 114)) (.atom 3)))))) (.add (.mul (.atom 6) (.add (.lit 48) (.add (.mul (.lit 18) (.atom 4)) (.mul (.lit 241) (.atom 1))))) (.add (.add (.mul (.lit 48) (.pow (.atom 4) 2)) (.add (.mul (.lit 432) (.atom 20)) (.mul (.neg (.lit 84)) (.mul (.atom 4) (.atom 16))))) (.add (.mul (.neg (.lit 72)) (.atom 13)) (.add (.mul (.lit 108) (.mul (.atom 1) (.atom 20))) (.mul (.lit 60) (.mul (.atom 3) (.atom 16))))))))) (.add (.mul (.atom 1) (.add (.mul (.atom 6) (.add (.add (.neg (.lit 288)) (.mul (.lit 3) (.atom 1))) (.add (.mul (.lit 48) (.atom 12)) (.mul (.neg (.lit 108)) (.atom 16))))) (.add (.mul (.atom 12) (.add (.mul (.lit 12) (.atom 12)) (.add (.mul (.neg (.lit 9)) (.mul (.atom 1) (.atom 12))) (.mul (.lit 36) (.atom 16))))) (.add (.add (.mul (.lit 42) (.atom 13)) (.mul (.neg (.lit 18)) (.mul (.atom 1) (.atom 13)))) (.add (.mul (.neg (.lit 96)) (.atom 20)) (.mul (.lit 36) (.atom 17))))))) (.add (.mul (.atom 6) (.add (.add (.lit 1152) (.add (.mul (.lit 77) (.atom 6)) (.mul (.lit 68) (.atom 3)))) (.add (.mul (.neg (.lit 64)) (.atom 16)) (.add (.mul (.lit 96) (.atom 5)) (.mul (.lit 534) (.atom 12)))))) (.add (.mul (.atom 12) (.add (.mul (.neg (.lit 96)) (.atom 12)) (.add (.mul (.lit 192) (.atom 16)) (.mul (.lit 36) (.atom 7))))) (.add (.add (.mul (.neg (.lit 96)) (.atom 13)) (.add (.mul (.lit 48) (.atom 17)) (.mul (.neg (.lit 144)) (.pow (.atom 16) 2)))) (.add (.mul (.lit 384) (.atom 20)) (.add (.mul (.neg (.lit 48)) (.mul (.atom 3) (.atom 20))) (.mul (.neg (.lit 24)) (.mul (.atom 7) (.atom 16)))))))))))
noncomputable def facJ2 : Term55 := (.div (.mul (.neg (.lit 1)) (.pow (.atom 2) 6)) (.pow (.atom 0) 6))
theorem soundJ2 : measure (dJ PackT.Data.atom 2) lineJ2 facJ2 = true := by
  decide +kernel

theorem useJ2 (f : Facts σ) : ev σ lineJ2=0 :=
  certify f (f.J 2) soundJ2

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
