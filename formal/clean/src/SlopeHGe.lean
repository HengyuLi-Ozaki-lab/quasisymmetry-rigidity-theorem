import RulesGe
import RawHGe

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


noncomputable def exprSlopeH : Term55 := (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) (.sub (.mul (.mul (.mul (.atom 1) (.atom 2)) (.add (.sub (.add (.mul (.mul (.lit 8) (.pow (.atom 1) 2)) (.atom 14)) (.mul (.lit 2) (.pow (.atom 1) 2))) (.atom 14)) (.lit 5))) (.atom 12)) (.mul (.mul (.mul (.pow (.atom 2) 2) (.atom 14)) (.sub (.add (.sub (.mul (.mul (.lit 8) (.pow (.atom 1) 2)) (.atom 14)) (.mul (.lit 10) (.pow (.atom 1) 2))) (.atom 14)) (.lit 1))) (.atom 13))))

theorem checkSlopeH : zeroCheck ((runCode exprSlopeH).plus
    (Dual.expand (atoms rule_frac) rowH).rate.neg)=true := by decide +kernel

theorem readSlopeH (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) rule_frac) (tiny : Reduces O (k h*source h r rowH) 0) :
    ((4 * ((m.a:ℂ) ^ 2)) * ((((t * w) * (((((8 * (t ^ 2)) * g.d) + (2 * (t ^ 2))) - g.d) + 5)) * g.U) - ((((w ^ 2) * g.d) * (((((8 * (t ^ 2)) * g.d) - (10 * (t ^ 2))) + g.d) - 1)) * g.T))) = 0 := by
  have r0 := (g.zeros r nw ok rowH tiny).2
  have z := inferred (g.nz r nw) r0 exprSlopeH checkSlopeH
  change ((((4:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * ((((t * w) * (((((((8:ℕ):ℂ) * (t ^ 2)) * g.d) + (((2:ℕ):ℂ) * (t ^ 2))) - g.d) + ((5:ℕ):ℂ))) * g.U) - ((((w ^ 2) * g.d) * (((((((8:ℕ):ℂ) * (t ^ 2)) * g.d) - (((10:ℕ):ℂ) * (t ^ 2))) + g.d) - ((1:ℕ):ℂ))) * g.T))) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FastGe
