import Label0z
import Tag0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Static0z
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 210000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y

noncomputable def codeH : Term55 := (.add (.add (.sub (.sub (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.mul (.mul (.mul (.lit 3) (.atom 5)) (.pow (.atom 2) 3)) (.atom 3)) (.mul (.mul (.atom 5) (.pow (.atom 2) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 3)) (.atom 3)) (.atom 4)) (.atom 6))) (.mul (.mul (.mul (.lit 7) (.pow (.atom 2) 3)) (.atom 3)) (.atom 4))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 3)) (.atom 3)) (.atom 52))) (.mul (.mul (.lit 12) (.pow (.atom 2) 3)) (.atom 12))) (.mul (.mul (.lit 32) (.pow (.atom 2) 3)) (.atom 9))) (.mul (.mul (.lit 24) (.pow (.atom 2) 3)) (.atom 6))) (.mul (.lit 12) (.pow (.atom 2) 3))) (.mul (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 4)) (.atom 8))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 3)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 4) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 12) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.atom 3)) (.atom 11))) (.mul (.mul (.mul (.lit 5) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 7) 2))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 3)) (.atom 8))) (.mul (.mul (.mul (.lit 14) (.pow (.atom 2) 2)) (.atom 43)) (.atom 4))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.atom 43)) (.atom 52))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 53)) (.atom 41))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.atom 53)) (.atom 42))) (.mul (.mul (.mul (.lit 12) (.pow (.atom 2) 2)) (.atom 13)) (.atom 41))) (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 54))) (.mul (.mul (.mul (.mul (.lit 10) (.pow (.atom 2) 2)) (.atom 4)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 7) (.pow (.atom 2) 2)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 10) (.pow (.atom 2) 2)) (.atom 4)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.atom 4)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 36) (.pow (.atom 2) 2)) (.atom 10)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) (.atom 6)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) (.atom 7)) (.atom 42))) (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 32) (.pow (.atom 2) 2)) (.atom 52)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 3) 2)) (.pow (.atom 8) 2))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.atom 15)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.atom 4)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 18) (.atom 2)) (.atom 3)) (.atom 7)) (.atom 8)) (.atom 41))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 43)) (.atom 8))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 14)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 11)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 6)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.atom 2) (.pow (.atom 7) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 20) (.atom 2)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 8)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 8) (.atom 3)) (.pow (.atom 8) 2)) (.pow (.atom 41) 2)))

theorem testH : SmallAB.test 0 2 6
    ((runCode (.mul (.pow (.atom 0) 2) codeH)).plus ((runCode (.mul (.lit 4) (.pow (.atom 2) 2))).mul (shiftedH 3)).neg) = true := by decide +kernel

theorem vanishH (r : Remaining) (rows : FieldRows h r)
    (g : Time0u.Base h O co w) (it : torque h∈O) :
    Reduces O (readW0q h r codeH) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  obtain ⟨s,one,_,small⟩ := pole_inverse g.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
  have k1 : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have box := SmallAB.physical (q:=0) r g.tng co (as_member g.shear) sk O.one_mem k1
    (by rw [pow_zero,one_mul,one_mul];exact it)
  have mul := (runCode_spec h r (.mul (.lit 4) (.pow (.atom 2) 2))).mul (correctShift r rows 3)
  rw [mul_zero] at mul
  have code := (runCode_spec h r (.mul (.pow (.atom 0) 2) codeH)).plus mul.neg
  rw [neg_zero,add_zero] at code
  have red := box.transfer code testH
  rw [one_pow,mul_one] at red
  change Reduces O ((k h)⁻¹^2*(k h^2 * readW0q h r codeH)) 0 at red
  rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at red
  exact red

end QSR.Integration.Ord.AxisField.Lower.Static0z
