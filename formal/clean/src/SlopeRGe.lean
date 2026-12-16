import RulesGe
import RawRGe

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


noncomputable def exprSlopeR : Term55 := (.add (.mul (.mul (.mul (.mul (.mul (.neg (.lit 4)) (.atom 0)) (.atom 2)) (.add (.mul (.lit 4) (.pow (.atom 1) 2)) (.lit 1))) (.sub (.atom 14) (.lit 3))) (.atom 12)) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 8) (.atom 0)) (.atom 1)) (.pow (.atom 2) 2)) (.sub (.atom 14) (.lit 3))) (.sub (.mul (.lit 2) (.atom 14)) (.lit 3))) (.atom 13)))

theorem checkSlopeR : zeroCheck ((runCode exprSlopeR).plus
    (Dual.expand (atoms rule_frac) rowR).rate.neg)=true := by decide +kernel

theorem readSlopeR (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) rule_frac) (tiny : Reduces O (k h*source h r rowR) 0) :
    (((((((-4) * (m.a:ℂ)) * w) * ((4 * (t ^ 2)) + 1)) * (g.d - 3)) * g.U) + ((((((8 * (m.a:ℂ)) * t) * (w ^ 2)) * (g.d - 3)) * ((2 * g.d) - 3)) * g.T)) = 0 := by
  have r0 := (g.zeros r nw ok rowR tiny).2
  have z := inferred (g.nz r nw) r0 exprSlopeR checkSlopeR
  change (((((((-((4:ℕ):ℂ)) * (m.a:ℂ)) * w) * ((((4:ℕ):ℂ) * (t ^ 2)) + ((1:ℕ):ℂ))) * (g.d - ((3:ℕ):ℂ))) * g.U) + ((((((((8:ℕ):ℂ) * (m.a:ℂ)) * t) * (w ^ 2)) * (g.d - ((3:ℕ):ℂ))) * ((((2:ℕ):ℂ) * g.d) - ((3:ℕ):ℂ))) * g.T)) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FastGe
