import GradeStc

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong

noncomputable def high : Term55 := (.add (.sub (.sub (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul (.mul (.mul (.lit 576) (.atom 1)) (.pow (.atom 2) 2)) (.atom 4)) (.mul (.mul (.mul (.lit 1152) (.atom 1)) (.pow (.atom 2) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 384) (.atom 29)) (.pow (.atom 2) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 768) (.atom 29)) (.pow (.atom 2) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 192) (.atom 30)) (.pow (.atom 2) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 384) (.atom 30)) (.pow (.atom 2) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 288) (.atom 5)) (.pow (.atom 2) 3)) (.atom 3))) (.mul (.mul (.mul (.lit 96) (.atom 5)) (.pow (.atom 2) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.lit 768) (.atom 32)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 768) (.atom 33)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 384) (.atom 36)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.atom 4)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.atom 3)) (.atom 4)) (.atom 6))) (.mul (.mul (.mul (.lit 1584) (.pow (.atom 2) 3)) (.atom 3)) (.atom 4))) (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 3)) (.atom 3)) (.atom 6)) (.atom 52))) (.mul (.mul (.mul (.lit 1728) (.pow (.atom 2) 3)) (.atom 3)) (.atom 52))) (.mul (.mul (.lit 1152) (.pow (.atom 2) 3)) (.atom 12))) (.mul (.mul (.lit 3072) (.pow (.atom 2) 3)) (.atom 9))) (.mul (.mul (.lit 3648) (.pow (.atom 2) 3)) (.atom 6))) (.mul (.lit 2496) (.pow (.atom 2) 3))) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 4)) (.atom 8))) (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 8)) (.atom 52))) (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.atom 3)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 4) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 2)) (.atom 3)) (.atom 11))) (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 2)) (.atom 3)) (.atom 6)) (.atom 8))) (.mul (.mul (.mul (.lit 480) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 7) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 2)) (.atom 3)) (.atom 7)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 1440) (.pow (.atom 2) 2)) (.atom 3)) (.atom 8))) (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 2)) (.atom 13)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.atom 4)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 1440) (.pow (.atom 2) 2)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 3456) (.pow (.atom 2) 2)) (.atom 10)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 576) (.pow (.atom 2) 2)) (.atom 6)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 2)) (.atom 6)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 2592) (.pow (.atom 2) 2)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 2)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 1152) (.atom 2)) (.atom 3)) (.atom 15)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 192) (.atom 2)) (.atom 3)) (.atom 4)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.atom 2)) (.atom 3)) (.atom 7)) (.atom 8)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 384) (.atom 2)) (.atom 3)) (.atom 8)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 768) (.atom 2)) (.atom 14)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 3072) (.atom 2)) (.atom 11)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 768) (.atom 2)) (.atom 6)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 96) (.atom 2)) (.pow (.atom 7) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 1536) (.atom 2)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 576) (.atom 3)) (.pow (.atom 8) 2)) (.pow (.atom 41) 2)))
noncomputable def next : Term55 := (.sub (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.mul (.mul (.mul (.mul (.neg (.lit 672)) (.atom 1)) (.pow (.atom 2) 2)) (.atom 4)) (.atom 41)) (.mul (.mul (.mul (.lit 144) (.atom 1)) (.pow (.atom 2) 2)) (.atom 7))) (.mul (.mul (.mul (.mul (.lit 576) (.atom 1)) (.pow (.atom 2) 2)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 960) (.atom 16)) (.pow (.atom 2) 2)) (.atom 4)) (.atom 41))) (.mul (.mul (.mul (.lit 576) (.atom 16)) (.pow (.atom 2) 2)) (.atom 7))) (.mul (.mul (.mul (.mul (.lit 1152) (.atom 16)) (.pow (.atom 2) 2)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 864) (.atom 29)) (.pow (.atom 2) 2)) (.atom 4)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 1728) (.atom 29)) (.pow (.atom 2) 2)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 2496) (.atom 32)) (.pow (.atom 2) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 2496) (.atom 33)) (.pow (.atom 2) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 384) (.atom 36)) (.pow (.atom 2) 2)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 2496) (.pow (.atom 2) 3)) (.atom 3)) (.atom 4)) (.atom 41))) (.mul (.mul (.mul (.lit 1536) (.pow (.atom 2) 3)) (.atom 6)) (.atom 41))) (.mul (.mul (.lit 1728) (.pow (.atom 2) 3)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 2)) (.atom 3)) (.atom 8)) (.atom 41))) (.mul (.mul (.mul (.lit 2688) (.pow (.atom 2) 2)) (.atom 4)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.lit 864) (.pow (.atom 2) 2)) (.atom 7)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 1536) (.pow (.atom 2) 2)) (.atom 52)) (.pow (.atom 41) 3)))
noncomputable def pair : Term55 := .mul (.pow (.atom 0) 3) (.add (.mul (.atom 0) high) next)
theorem refined_test : level3
    ((runCode pair).plus (runCode (remap refined parts)).neg) = true := by decide +kernel

theorem read (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O (X h)⁻¹ 1) (ok : X h/k h∈O)
    (z : Scaled O (X h)⁻¹ (fitted h r)) :
    Reduces O (X h*pval (fitted h r) high+pval (fitted h r) next) 0 := by
  have nx : X h ≠ 0 := by intro q;have v := g.one;rw [q,mul_zero] at v;exact zero_ne_one v
  have a := vanish r rows g ok
  rw [read_same _ _ nx] at a
  have b := pval_spec _ (right_ne_zero_of_mul z.nz)
  have d := lift3 z g.te ((b pair).plus (b (remap refined parts)).neg) refined_test
  have y := a.add d
  rw [zero_add] at y
  change Reduces O ((X h)⁻¹^3*_+(X h)⁻¹^3*(X h^3*
    (X h*pval (fitted h r) high+pval (fitted h r) next)+ -_)) 0 at y
  rw [←mul_add,add_comm _ (-_),←add_assoc,add_neg_cancel,zero_add,inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ nx)] at y
  exact y

end QSR.Integration.Ord.AxisField.Lower.Delay
