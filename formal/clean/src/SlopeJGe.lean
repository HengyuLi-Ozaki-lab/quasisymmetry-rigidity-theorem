import RulesGe
import RawJGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


noncomputable def exprSlopeJ : Term55 := (.add (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 0) 2)) (.atom 2)) (.add (.sub (.add (.sub (.mul (.mul (.lit 16) (.pow (.pow (.atom 1) 2) 2)) (.atom 14)) (.mul (.lit 388) (.pow (.pow (.atom 1) 2) 2))) (.mul (.mul (.lit 22) (.pow (.atom 1) 2)) (.atom 14))) (.mul (.lit 150) (.pow (.atom 1) 2))) (.lit 1))) (.atom 12)) (.mul (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 2)) (.atom 1)) (.pow (.atom 2) 2)) (.sub (.add (.add (.sub (.mul (.mul (.lit 166) (.pow (.atom 1) 2)) (.atom 14)) (.mul (.lit 256) (.pow (.atom 1) 2))) (.pow (.atom 14) 2)) (.atom 14)) (.lit 13))) (.atom 13)))

theorem checkSlopeJ : zeroCheck ((runCode exprSlopeJ).plus
    (Dual.expand (atoms rule_frac) rowJ).rate.neg)=true := by decide +kernel

theorem readSlopeJ (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) rule_frac) (tiny : Reduces O (k h*source h r rowJ) 0) :
    (((((24 * ((m.a:ℂ) ^ 2)) * w) * ((((((16 * ((t ^ 2) ^ 2)) * g.d) - (388 * ((t ^ 2) ^ 2))) + ((22 * (t ^ 2)) * g.d)) - (150 * (t ^ 2))) + 1)) * g.U) + (((((48 * ((m.a:ℂ) ^ 2)) * t) * (w ^ 2)) * ((((((166 * (t ^ 2)) * g.d) - (256 * (t ^ 2))) + (g.d ^ 2)) + g.d) - 13)) * g.T)) = 0 := by
  have r0 := (g.zeros r nw ok rowJ tiny).2
  have z := inferred (g.nz r nw) r0 exprSlopeJ checkSlopeJ
  change (((((((24:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * w) * ((((((((16:ℕ):ℂ) * ((t ^ 2) ^ 2)) * g.d) - (((388:ℕ):ℂ) * ((t ^ 2) ^ 2))) + ((((22:ℕ):ℂ) * (t ^ 2)) * g.d)) - (((150:ℕ):ℂ) * (t ^ 2))) + ((1:ℕ):ℂ))) * g.U) + (((((((48:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * t) * (w ^ 2)) * ((((((((166:ℕ):ℂ) * (t ^ 2)) * g.d) - (((256:ℕ):ℂ) * (t ^ 2))) + (g.d ^ 2)) + g.d) - ((13:ℕ):ℂ))) * g.T)) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FastGe
