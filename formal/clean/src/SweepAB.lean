import BoxAB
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
namespace SmallAB
open FaceZ


noncomputable def fac0 : Term55 := (.mul (.neg (.lit 12)) (.atom 41))
noncomputable def fac1 : Term55 := (.add (.sub (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.mul (.lit 24) (.pow (.atom 41) 2))) (.mul (.mul (.lit 24) (.atom 41)) (.atom 42)))
noncomputable def fac2 : Term55 := (.sub (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.add (.add (.mul (.mul (.mul (.neg (.lit 11)) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.mul (.mul (.mul (.lit 12) (.pow (.atom 2) 2)) (.atom 3)) (.atom 52))) (.mul (.mul (.lit 30) (.pow (.atom 2) 2)) (.atom 6))) (.mul (.lit 72) (.pow (.atom 2) 2))) (.div (.mul (.mul (.lit 20) (.pow (.atom 2) 2)) (.pow (.atom 41) 2)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.mul (.lit 20) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 20) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 24) (.atom 2)) (.atom 3)) (.atom 8))) (.mul (.mul (.mul (.lit 24) (.atom 2)) (.atom 53)) (.atom 41))) (.mul (.mul (.mul (.lit 38) (.atom 2)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 18) (.atom 2)) (.atom 4)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 33) (.atom 2)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 7)) (.atom 42))) (.mul (.mul (.mul (.lit 55) (.atom 2)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 20) (.pow (.atom 0) 2)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.lit 20) (.pow (.atom 0) 2)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.lit 12) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 12) (.atom 8)) (.atom 41)) (.atom 42)))
noncomputable def fac3 : Term55 := (.add (.sub (.sub (.add (.sub (.add (.sub (.sub (.div (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.atom 41)) (.pow (.atom 0) 2)) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 43) (.atom 2)) (.atom 4)) (.atom 41))) (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 4)) (.atom 42))) (.mul (.mul (.lit 3) (.atom 2)) (.atom 7))) (.mul (.mul (.mul (.lit 28) (.atom 2)) (.atom 52)) (.atom 41))) (.mul (.mul (.lit 8) (.pow (.atom 0) 2)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.lit 6) (.atom 8)) (.atom 41)))
noncomputable def fac4 : Term55 := (.add (.sub (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.atom 4)) (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) (.atom 41)) (.atom 42)))
noncomputable def fac5 : Term55 := (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.atom 41))
noncomputable def sweep : PackT.Data := ((runCode (.mul (.lit 2) (.atom 2))).mul ((((((LiftAA.total.plus ((runCode fac0).mul CellsV.snap13393)).plus ((runCode fac1).mul (shiftedH 3))).plus ((runCode fac2).mul (cacheV 4))).plus ((runCode fac3).mul (cacheV 3))).plus ((runCode fac4).mul (cacheV 2))).plus ((runCode fac5).mul (cacheV 1))))

theorem sweep_correct (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 sweep := by
  have v := cached r rows 7
  have z : runCode (equationsT1 7) = CellsV.snap13393 := CellsV.valueY1V
  rw [←cacheV_correct,z] at v
  have b := (runCode_spec h r (.mul (.lit 2) (.atom 2))).mul (((((((LiftAA.totalCorrect r rows).plus ((runCode_spec h r fac0).mul v)).plus ((runCode_spec h r fac1).mul (correctShift r rows 3))).plus ((runCode_spec h r fac2).mul (cached r rows 4))).plus ((runCode_spec h r fac3).mul (cached r rows 3))).plus ((runCode_spec h r fac4).mul (cached r rows 2))).plus ((runCode_spec h r fac5).mul (cached r rows 1)))
  simp only [mul_zero,add_zero] at b
  exact b
noncomputable def c0 : Term55 := (.mul (.lit 144) (.pow (.atom 2) 2))
noncomputable def c1 : Term55 := (.mul (.mul (.mul (.neg (.lit 108)) (.pow (.atom 2) 2)) (.atom 3)) (.atom 7))
noncomputable def c2 : Term55 := (.add (.sub (.sub (.mul (.mul (.mul (.lit 36) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.atom 6))) (.mul (.lit 192) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 72) (.atom 2)) (.atom 3)) (.atom 8)))
noncomputable def c3 : Term55 := (.add (.add (.add (.add (.sub (.sub (.add (.sub (.sub (.sub (.add (.sub (.add (.mul (.mul (.mul (.lit 72) (.atom 5)) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.mul (.mul (.mul (.lit 9) (.pow (.atom 2) 3)) (.pow (.atom 3) 3)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 3)) (.atom 3)) (.atom 12))) (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 3)) (.atom 3)) (.atom 9))) (.mul (.mul (.mul (.lit 36) (.pow (.atom 2) 3)) (.atom 3)) (.pow (.atom 6) 2))) (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 3)) (.atom 3)) (.atom 6))) (.mul (.mul (.lit 168) (.pow (.atom 2) 3)) (.atom 3))) (.mul (.mul (.mul (.mul (.lit 36) (.pow (.atom 2) 2)) (.pow (.atom 3) 3)) (.atom 4)) (.atom 8))) (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 14))) (.mul (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 11))) (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 6)) (.atom 8))) (.mul (.mul (.mul (.lit 54) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.pow (.atom 7) 2))) (.mul (.mul (.mul (.lit 168) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 8)))
noncomputable def c4 : Term55 := (.sub (.add (.add (.add (.add (.sub (.mul (.mul (.mul (.mul (.neg (.lit 27)) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 4)) (.atom 7)) (.mul (.mul (.mul (.lit 216) (.pow (.atom 2) 2)) (.atom 3)) (.atom 13))) (.mul (.mul (.mul (.lit 648) (.pow (.atom 2) 2)) (.atom 3)) (.atom 10))) (.mul (.mul (.mul (.mul (.lit 270) (.pow (.atom 2) 2)) (.atom 3)) (.atom 6)) (.atom 7))) (.mul (.mul (.mul (.lit 468) (.pow (.atom 2) 2)) (.atom 3)) (.atom 7))) (.mul (.mul (.mul (.lit 216) (.atom 2)) (.pow (.atom 3) 2)) (.atom 15))) (.mul (.mul (.mul (.mul (.lit 216) (.atom 2)) (.pow (.atom 3) 2)) (.atom 7)) (.atom 8)))
noncomputable def c5 : Term55 := (.add (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul (.mul (.mul (.neg (.lit 72)) (.atom 5)) (.pow (.atom 2) 2)) (.atom 3)) (.mul (.mul (.mul (.lit 9) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.mul (.lit 18) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.atom 6))) (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4))) (.mul (.mul (.lit 216) (.pow (.atom 2) 2)) (.atom 12))) (.mul (.mul (.lit 576) (.pow (.atom 2) 2)) (.atom 9))) (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.pow (.atom 6) 2))) (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.atom 6))) (.mul (.lit 120) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 18) (.atom 2)) (.pow (.atom 3) 2)) (.atom 4)) (.atom 8))) (.mul (.mul (.mul (.lit 216) (.atom 2)) (.atom 3)) (.atom 14))) (.mul (.mul (.mul (.lit 720) (.atom 2)) (.atom 3)) (.atom 11))) (.mul (.mul (.mul (.mul (.lit 252) (.atom 2)) (.atom 3)) (.atom 6)) (.atom 8))) (.mul (.mul (.mul (.lit 108) (.atom 2)) (.atom 3)) (.pow (.atom 7) 2))) (.mul (.mul (.mul (.lit 408) (.atom 2)) (.atom 3)) (.atom 8))) (.mul (.mul (.lit 144) (.pow (.atom 3) 2)) (.pow (.atom 8) 2)))
noncomputable def c6 : Term55 := (.add (.sub (.sub (.sub (.sub (.add (.mul (.mul (.mul (.mul (.neg (.lit 9)) (.atom 2)) (.atom 3)) (.atom 4)) (.atom 7)) (.mul (.mul (.lit 72) (.atom 2)) (.atom 13))) (.mul (.mul (.lit 216) (.atom 2)) (.atom 10))) (.mul (.mul (.mul (.lit 72) (.atom 2)) (.atom 6)) (.atom 7))) (.mul (.mul (.lit 108) (.atom 2)) (.atom 7))) (.mul (.mul (.lit 72) (.atom 3)) (.atom 15))) (.mul (.mul (.mul (.lit 90) (.atom 3)) (.atom 7)) (.atom 8)))

noncomputable def topAB : Term55 :=
  let w := Term55.atom 41
  let x := Term55.atom 42
  .mul (.pow (.atom 0) 2) (.add (.add (.mul c0 (.pow x 2)) (.mul (.add c1 (.mul c2 w)) x))
    (.add (.add (.add c3 (.mul c4 w)) (.mul c5 (.pow w 2))) (.mul c6 (.pow w 3))))

theorem testSweep : test 0 2 2 ((runCode topAB).plus sweep.neg) = true := by decide +kernel
theorem testRad : test 0 2 2 ((runCode downR).plus lowerR.neg) = true := by decide +kernel

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
