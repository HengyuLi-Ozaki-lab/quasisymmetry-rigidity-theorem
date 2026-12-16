import FactsTR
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
namespace CommonTR
open FaceZ





open CommonTQ Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def lineV1 : Term55 := (.div (.mul (.lit 3352873216) (.atom 17)) (.lit 13771521))
theorem soundV1 : zeroCheck ((run PackT.Data.atom lineV1).plus
    (dV PackT.Data.atom 1).neg)=true := by decide +kernel

theorem useV1 (f : Facts σ) : ev σ lineV1=0 :=
  certify f (f.row.velo 1) soundV1

noncomputable def lineV2 : Term55 := (.div (.add (.mul (.neg (.lit 429763488)) (.mul (.atom 17) (.atom 22))) (.add (.mul (.lit 3352873216) (.atom 18)) (.mul (.neg (.lit 3352873216)) (.mul (.atom 0) (.atom 2))))) (.lit 13771521))
theorem soundV2 : zeroCheck ((run PackT.Data.atom lineV2).plus
    (dV PackT.Data.atom 2).neg)=true := by decide +kernel

theorem useV2 (f : Facts σ) : ev σ lineV2=0 :=
  certify f (f.row.velo 2) soundV2

noncomputable def lineV3 : Term55 := (.div (.add (.mul (.atom 22) (.add (.mul (.lit 13771521) (.mul (.atom 17) (.atom 22))) (.add (.mul (.neg (.lit 429763488)) (.atom 18)) (.mul (.lit 429763488) (.mul (.atom 0) (.atom 2)))))) (.add (.mul (.neg (.lit 429763488)) (.mul (.atom 17) (.atom 23))) (.add (.mul (.lit 3352873216) (.atom 19)) (.mul (.lit 429763488) (.mul (.atom 0) (.atom 15)))))) (.lit 13771521))
theorem soundV3 : zeroCheck ((run PackT.Data.atom lineV3).plus
    (dV PackT.Data.atom 3).neg)=true := by decide +kernel

theorem useV3 (f : Facts σ) : ev σ lineV3=0 :=
  certify f (f.row.velo 3) soundV3

noncomputable def lineV4 : Term55 := (.div (.add (.mul (.atom 22) (.add (.add (.mul (.lit 27543042) (.mul (.atom 17) (.atom 23))) (.mul (.lit 13771521) (.mul (.atom 18) (.atom 22)))) (.add (.mul (.mul (.neg (.lit 13771521)) (.atom 0)) (.mul (.atom 2) (.atom 22))) (.add (.mul (.neg (.lit 429763488)) (.atom 19)) (.mul (.neg (.lit 27543042)) (.mul (.atom 0) (.atom 15))))))) (.add (.mul (.atom 0) (.add (.mul (.lit 429763488) (.mul (.atom 2) (.atom 23))) (.add (.mul (.neg (.lit 214881744)) (.atom 1)) (.mul (.lit 429763488) (.atom 32))))) (.add (.mul (.neg (.lit 429763488)) (.mul (.atom 17) (.atom 24))) (.add (.mul (.neg (.lit 429763488)) (.mul (.atom 18) (.atom 23))) (.mul (.lit 3352873216) (.atom 20)))))) (.lit 13771521))
theorem soundV4 : zeroCheck ((run PackT.Data.atom lineV4).plus
    (dV PackT.Data.atom 4).neg)=true := by decide +kernel

theorem useV4 (f : Facts σ) : ev σ lineV4=0 :=
  certify f (f.row.velo 4) soundV4

noncomputable def lineV5 : Term55 := (.div (.add (.mul (.atom 22) (.add (.mul (.atom 0) (.add (.mul (.neg (.lit 27543042)) (.mul (.atom 2) (.atom 23))) (.add (.mul (.lit 13771521) (.atom 1)) (.mul (.neg (.lit 27543042)) (.atom 32))))) (.add (.add (.mul (.lit 27543042) (.mul (.atom 17) (.atom 24))) (.mul (.lit 27543042) (.mul (.atom 18) (.atom 23)))) (.add (.mul (.lit 13771521) (.mul (.atom 19) (.atom 22))) (.mul (.neg (.lit 429763488)) (.atom 20)))))) (.add (.mul (.atom 0) (.add (.mul (.lit 429763488) (.mul (.atom 2) (.atom 24))) (.add (.mul (.neg (.lit 27543042)) (.mul (.atom 15) (.atom 23))) (.mul (.lit 429763488) (.atom 33))))) (.add (.add (.mul (.neg (.lit 429763488)) (.mul (.atom 17) (.atom 25))) (.mul (.neg (.lit 429763488)) (.mul (.atom 18) (.atom 24)))) (.add (.mul (.lit 13771521) (.mul (.atom 17) (.pow (.atom 23) 2))) (.add (.mul (.neg (.lit 429763488)) (.mul (.atom 19) (.atom 23))) (.mul (.lit 3352873216) (.atom 21))))))) (.lit 13771521))
theorem soundV5 : zeroCheck ((run PackT.Data.atom lineV5).plus
    (dV PackT.Data.atom 5).neg)=true := by decide +kernel

theorem useV5 (f : Facts σ) : ev σ lineV5=0 :=
  certify f (f.row.velo 5) soundV5

noncomputable def lineU1 : Term55 := (.div (.add (.mul (.lit 3711) (.atom 22)) (.add (.mul (.lit 115808) (.atom 17)) (.mul (.lit 115808) (.atom 27)))) (.lit 3711))
theorem soundU1 : zeroCheck ((run PackT.Data.atom lineU1).plus
    (dU PackT.Data.atom 1).neg)=true := by decide +kernel

theorem useU1 (f : Facts σ) : ev σ lineU1=0 :=
  certify f (f.row.mass 1) soundU1

noncomputable def lineU2 : Term55 := (.div (.add (.add (.mul (.lit 7422) (.atom 23)) (.mul (.neg (.lit 3711)) (.mul (.atom 17) (.atom 22)))) (.add (.mul (.neg (.lit 7422)) (.mul (.atom 22) (.atom 27))) (.add (.mul (.lit 115808) (.atom 18)) (.mul (.lit 115808) (.atom 28))))) (.lit 3711))
theorem soundU2 : zeroCheck ((run PackT.Data.atom lineU2).plus
    (dU PackT.Data.atom 2).neg)=true := by decide +kernel

theorem useU2 (f : Facts σ) : ev σ lineU2=0 :=
  certify f (f.row.mass 2) soundU2

noncomputable def lineU3 : Term55 := (.div (.add (.add (.mul (.lit 11133) (.atom 24)) (.add (.mul (.neg (.lit 3711)) (.mul (.atom 18) (.atom 22))) (.mul (.neg (.lit 7422)) (.mul (.atom 23) (.atom 27))))) (.add (.mul (.neg (.lit 7422)) (.mul (.atom 22) (.atom 28))) (.add (.mul (.lit 115808) (.atom 19)) (.mul (.lit 115808) (.atom 29))))) (.lit 3711))
theorem soundU3 : zeroCheck ((run PackT.Data.atom lineU3).plus
    (dU PackT.Data.atom 3).neg)=true := by decide +kernel

theorem useU3 (f : Facts σ) : ev σ lineU3=0 :=
  certify f (f.row.mass 3) soundU3

noncomputable def lineU4 : Term55 := (.div (.add (.add (.add (.mul (.lit 14844) (.atom 25)) (.mul (.lit 3711) (.mul (.atom 17) (.atom 24)))) (.add (.mul (.neg (.lit 3711)) (.mul (.atom 19) (.atom 22))) (.mul (.neg (.lit 7422)) (.mul (.atom 24) (.atom 27))))) (.add (.add (.mul (.neg (.lit 7422)) (.mul (.atom 23) (.atom 28))) (.mul (.neg (.lit 7422)) (.mul (.atom 22) (.atom 29)))) (.add (.mul (.lit 115808) (.atom 20)) (.mul (.lit 115808) (.atom 30))))) (.lit 3711))
theorem soundU4 : zeroCheck ((run PackT.Data.atom lineU4).plus
    (dU PackT.Data.atom 4).neg)=true := by decide +kernel

theorem useU4 (f : Facts σ) : ev σ lineU4=0 :=
  certify f (f.row.mass 4) soundU4

noncomputable def lineU5 : Term55 := (.div (.add (.add (.add (.mul (.lit 18555) (.atom 26)) (.mul (.lit 7422) (.mul (.atom 17) (.atom 25)))) (.add (.mul (.lit 3711) (.mul (.atom 18) (.atom 24))) (.add (.mul (.neg (.lit 3711)) (.mul (.atom 20) (.atom 22))) (.mul (.neg (.lit 7422)) (.mul (.atom 25) (.atom 27)))))) (.add (.add (.mul (.neg (.lit 7422)) (.mul (.atom 24) (.atom 28))) (.mul (.neg (.lit 7422)) (.mul (.atom 23) (.atom 29)))) (.add (.mul (.neg (.lit 7422)) (.mul (.atom 22) (.atom 30))) (.add (.mul (.lit 115808) (.atom 21)) (.mul (.lit 115808) (.atom 31)))))) (.lit 3711))
theorem soundU5 : zeroCheck ((run PackT.Data.atom lineU5).plus
    (dU PackT.Data.atom 5).neg)=true := by decide +kernel

theorem useU5 (f : Facts σ) : ev σ lineU5=0 :=
  certify f (f.row.mass 5) soundU5

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
