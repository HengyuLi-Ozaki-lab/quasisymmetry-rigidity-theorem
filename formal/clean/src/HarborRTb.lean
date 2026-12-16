import RulesTb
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


noncomputable def exprHarborR : Term55 := (.mul (.lit 8) (.sub (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 4) (.pow (.atom 1) 2)) (.atom 12)) (.atom 0)) (.atom 2)) (.mul (.mul (.mul (.lit 13) (.pow (.atom 1) 2)) (.pow (.atom 0) 2)) (.atom 1))) (.mul (.mul (.atom 12) (.atom 0)) (.atom 2))) (.mul (.mul (.mul (.mul (.lit 2) (.atom 13)) (.atom 0)) (.atom 1)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 5) (.pow (.atom 0) 2)) (.atom 1))) (.mul (.mul (.mul (.atom 0) (.atom 19)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.lit 2) (.atom 20)) (.atom 1)) (.pow (.atom 2) 2))))

theorem checkHarborR : zeroCheck ((runCode exprHarborR).plus
    (Dual.expand (atoms tb_whole) rowR).rate.neg)=true := by decide +kernel

theorem readHarborR (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) tb_whole) (tiny : Reduces O (k h*source h r rowR) 0) :
    (8 * ((((((((((4 * (t ^ 2)) * g.U) * (m.a:ℂ)) * w) + (((13 * (t ^ 2)) * ((m.a:ℂ) ^ 2)) * t)) + ((g.U * (m.a:ℂ)) * w)) + ((((2 * g.T) * (m.a:ℂ)) * t) * (w ^ 2))) + ((5 * ((m.a:ℂ) ^ 2)) * t)) + ((((m.a:ℂ) * (r.p₂ 1:ℂ)) * t) * w)) - (((2 * (r.p₂ 2:ℂ)) * t) * (w ^ 2)))) = 0 := by
  have r0 := (g.zeros r nw ok rowR tiny).2
  have z := inferred (g.nz r nw) r0 exprHarborR checkHarborR
  change (((8:ℕ):ℂ) * ((((((((((((4:ℕ):ℂ) * (t ^ 2)) * g.U) * (m.a:ℂ)) * w) + (((((13:ℕ):ℂ) * (t ^ 2)) * ((m.a:ℂ) ^ 2)) * t)) + ((g.U * (m.a:ℂ)) * w)) + ((((((2:ℕ):ℂ) * g.T) * (m.a:ℂ)) * t) * (w ^ 2))) + ((((5:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * t)) + ((((m.a:ℂ) * (r.p₂ 1:ℂ)) * t) * w)) - (((((2:ℕ):ℂ) * (r.p₂ 2:ℂ)) * t) * (w ^ 2)))) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FastGe
