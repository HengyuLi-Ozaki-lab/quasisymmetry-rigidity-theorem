import Tag0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT

noncomputable def tailR : Term55 := (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.add (.mul (.mul (.neg (.lit 2)) (.atom 5)) (.pow (.atom 2) 2)) (.mul (.mul (.lit 16) (.pow (.atom 2) 3)) (.pow (.atom 3) 2))) (.mul (.mul (.mul (.lit 32) (.pow (.atom 2) 2)) (.atom 3)) (.atom 43))) (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.atom 52))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 52) 2))) (.mul (.mul (.mul (.lit 28) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 32) (.pow (.atom 2) 2)) (.atom 3)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 28) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.atom 4)) (.atom 6))) (.mul (.mul (.lit 14) (.pow (.atom 2) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.atom 6)) (.atom 52))) (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.atom 4)) (.atom 8))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 3)) (.atom 8)) (.atom 52))) (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 43) 2))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 43)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 72) (.atom 2)) (.atom 43)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 43)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 44)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 44)) (.atom 42))) (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 53) 2))) (.mul (.mul (.mul (.mul (.lit 20) (.atom 2)) (.atom 53)) (.atom 4)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 53)) (.atom 4)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 40) (.atom 2)) (.atom 53)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 53)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 54)) (.atom 4))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 4)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 4)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 4)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 7)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 52) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 64) (.atom 2)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.mul (.lit 56) (.atom 2)) (.pow (.atom 41) 2)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 41)) (.pow (.atom 42) 3)))

theorem tested : SmallAB.test 0 0 6
    ((runCode (.add downR tailR)).plus lowerR.neg) = true := by decide +kernel

theorem readTail (r : Remaining) (rows : FieldRows h r)
    (g : Time0u.Base h O co w) (it : torque h∈O) :
    Reduces O (U₀ h * label h r + readW0q h r tailR) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  obtain ⟨s,one,_,small⟩ := pole_inverse g.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
  have k1 : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have box := SmallAB.physical (q:=0) r g.tng co (as_member g.shear) sk O.one_mem k1
    (by rw [pow_zero,one_mul,one_mul];exact it)
  have code := (runCode_spec h r (.add downR tailR)).plus (correctLower r rows).neg
  rw [neg_zero,add_zero] at code
  have red := box.transfer code tested
  rw [pow_zero,one_pow,one_mul,one_mul] at red
  change Reduces O (readW0q h r downR + readW0q h r tailR) 0 at red
  rw [downRRead] at red
  exact red

end QSR.Integration.Ord.AxisField.Lower.Bound0y
