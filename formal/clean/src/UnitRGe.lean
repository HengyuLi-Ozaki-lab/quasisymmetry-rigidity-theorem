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


noncomputable def exprUnitR : Term55 := (.mul (.mul (.neg (.lit 8)) (.atom 0)) (.add (.add (.sub (.sub (.sub (.mul (.mul (.mul (.neg (.lit 4)) (.pow (.atom 1) 2)) (.atom 12)) (.atom 2)) (.mul (.mul (.mul (.lit 61) (.pow (.atom 1) 2)) (.atom 0)) (.atom 1))) (.mul (.atom 12) (.atom 2))) (.mul (.mul (.mul (.lit 2) (.atom 13)) (.atom 1)) (.pow (.atom 2) 2))) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 3) (.atom 1)) (.pow (.atom 2) 2))))

theorem checkUnitR : zeroCheck ((runCode exprUnitR).plus
    (Dual.expand (atoms rule_whole) rowR).rate.neg)=true := by decide +kernel

theorem readUnitR (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) rule_whole) (tiny : Reduces O (k h*source h r rowR) 0) :
    (((-8) * (m.a:ℂ)) * (((((((((-4) * (t ^ 2)) * g.U) * w) - (((61 * (t ^ 2)) * (m.a:ℂ)) * t)) - (g.U * w)) - (((2 * g.T) * t) * (w ^ 2))) + ((m.a:ℂ) * t)) + (((m.lam:ℂ) * t) * (w ^ 2)))) = 0 := by
  have r0 := (g.zeros r nw ok rowR tiny).2
  have z := inferred (g.nz r nw) r0 exprUnitR checkUnitR
  change (((-((8:ℕ):ℂ)) * (m.a:ℂ)) * (((((((((-((4:ℕ):ℂ)) * (t ^ 2)) * g.U) * w) - (((((61:ℕ):ℂ) * (t ^ 2)) * (m.a:ℂ)) * t)) - (g.U * w)) - (((((2:ℕ):ℂ) * g.T) * t) * (w ^ 2))) + ((m.a:ℂ) * t)) + (((m.lam:ℂ) * t) * (w ^ 2)))) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FastGe
