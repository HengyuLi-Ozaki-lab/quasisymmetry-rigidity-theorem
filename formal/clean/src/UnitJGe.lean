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


noncomputable def exprUnitJ : Term55 := (.div (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.add (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.mul (.mul (.lit 116) (.pow (.pow (.atom 1) 2) 2)) (.pow (.atom 0) 3)) (.mul (.mul (.lit 124) (.pow (.atom 1) 2)) (.pow (.atom 0) 3))) (.mul (.mul (.mul (.lit 3) (.atom 4)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 6) (.pow (.atom 0) 3)) (.atom 8))) (.mul (.mul (.lit 18) (.pow (.atom 0) 3)) (.atom 5))) (.mul (.lit 26) (.pow (.atom 0) 3))) (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.atom 9)) (.atom 2))) (.mul (.mul (.mul (.lit 18) (.pow (.atom 0) 2)) (.atom 6)) (.atom 2))) (.mul (.mul (.mul (.lit 6) (.atom 0)) (.atom 10)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 18) (.atom 0)) (.atom 7)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 6) (.atom 11)) (.pow (.atom 2) 3)))) (.atom 0))

theorem checkUnitJ : zeroCheck ((runCode exprUnitJ).plus
    (Dual.expand (atoms rule_whole) rowJ).val.neg)=true := by decide +kernel

theorem readUnitJ (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) rule_whole) (tiny : Reduces O (k h*source h r rowJ) 0) :
    (((48 * (w ^ 2)) * ((((((((((((116 * ((t ^ 2) ^ 2)) * ((m.a:ℂ) ^ 3)) + ((124 * (t ^ 2)) * ((m.a:ℂ) ^ 3))) + (((3 * (r.K₀:ℂ)) * ((m.a:ℂ) ^ 2)) * (w ^ 2))) - ((6 * ((m.a:ℂ) ^ 3)) * (r.f₃ 0:ℂ))) + ((18 * ((m.a:ℂ) ^ 3)) * (r.m₂ 0:ℂ))) + (26 * ((m.a:ℂ) ^ 3))) + (((6 * ((m.a:ℂ) ^ 2)) * (r.f₃ 1:ℂ)) * w)) - (((18 * ((m.a:ℂ) ^ 2)) * (r.m₂ 1:ℂ)) * w)) - (((6 * (m.a:ℂ)) * (r.f₃ 2:ℂ)) * (w ^ 2))) + (((18 * (m.a:ℂ)) * (r.m₂ 2:ℂ)) * (w ^ 2))) + ((6 * (r.f₃ 3:ℂ)) * (w ^ 3)))) / (m.a:ℂ)) = 0 := by
  have r0 := (g.zeros r nw ok rowJ tiny).1
  have z := inferred (g.nz r nw) r0 exprUnitJ checkUnitJ
  change (((((48:ℕ):ℂ) * (w ^ 2)) * ((((((((((((((116:ℕ):ℂ) * ((t ^ 2) ^ 2)) * ((m.a:ℂ) ^ 3)) + ((((124:ℕ):ℂ) * (t ^ 2)) * ((m.a:ℂ) ^ 3))) + (((((3:ℕ):ℂ) * (r.K₀:ℂ)) * ((m.a:ℂ) ^ 2)) * (w ^ 2))) - ((((6:ℕ):ℂ) * ((m.a:ℂ) ^ 3)) * (r.f₃ 0:ℂ))) + ((((18:ℕ):ℂ) * ((m.a:ℂ) ^ 3)) * (r.m₂ 0:ℂ))) + (((26:ℕ):ℂ) * ((m.a:ℂ) ^ 3))) + (((((6:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * (r.f₃ 1:ℂ)) * w)) - (((((18:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * (r.m₂ 1:ℂ)) * w)) - (((((6:ℕ):ℂ) * (m.a:ℂ)) * (r.f₃ 2:ℂ)) * (w ^ 2))) + (((((18:ℕ):ℂ) * (m.a:ℂ)) * (r.m₂ 2:ℂ)) * (w ^ 2))) + ((((6:ℕ):ℂ) * (r.f₃ 3:ℂ)) * (w ^ 3)))) / (m.a:ℂ)) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FastGe
