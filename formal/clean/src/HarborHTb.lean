import RulesTb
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


noncomputable def exprHarborH : Term55 := (.mul (.lit 2) (.sub (.sub (.sub (.add (.add (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.mul (.mul (.neg (.lit 48)) (.pow (.pow (.atom 1) 2) 2)) (.pow (.atom 0) 3)) (.mul (.mul (.mul (.mul (.mul (.lit 20) (.pow (.atom 1) 2)) (.atom 12)) (.pow (.atom 0) 2)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.mul (.lit 4) (.pow (.atom 1) 2)) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 72) (.pow (.atom 1) 2)) (.pow (.atom 0) 3))) (.mul (.mul (.mul (.mul (.lit 4) (.pow (.atom 1) 2)) (.pow (.atom 0) 2)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 6) (.pow (.atom 1) 2)) (.pow (.atom 0) 2)) (.atom 19)) (.atom 2))) (.mul (.mul (.mul (.mul (.lit 12) (.pow (.atom 1) 2)) (.atom 0)) (.atom 20)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 2) (.atom 4)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 12)) (.pow (.atom 0) 2)) (.atom 1)) (.atom 2))) (.mul (.mul (.lit 6) (.pow (.atom 0) 3)) (.atom 8))) (.mul (.mul (.lit 16) (.pow (.atom 0) 3)) (.atom 5))) (.mul (.lit 18) (.pow (.atom 0) 3))) (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.atom 9)) (.atom 2))) (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 18) (.pow (.atom 0) 2)) (.atom 6)) (.atom 2))) (.mul (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.atom 19)) (.atom 2))) (.mul (.mul (.mul (.lit 6) (.atom 0)) (.atom 10)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 20) (.atom 0)) (.atom 7)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 6) (.atom 0)) (.atom 20)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 6) (.atom 11)) (.pow (.atom 2) 3))))

theorem checkHarborH : zeroCheck ((runCode exprHarborH).plus
    (Dual.expand (atoms tb_whole) rowH).rate.neg)=true := by decide +kernel

theorem readHarborH (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) tb_whole) (tiny : Reduces O (k h*source h r rowH) 0) :
    (2 * ((((((((((((((((((((((-48) * ((t ^ 2) ^ 2)) * ((m.a:ℂ) ^ 3)) + (((((20 * (t ^ 2)) * g.U) * ((m.a:ℂ) ^ 2)) * t) * w)) + ((((4 * (t ^ 2)) * g.T) * ((m.a:ℂ) ^ 2)) * (w ^ 2))) - ((72 * (t ^ 2)) * ((m.a:ℂ) ^ 3))) + ((((4 * (t ^ 2)) * ((m.a:ℂ) ^ 2)) * (m.lam:ℂ)) * (w ^ 2))) + ((((6 * (t ^ 2)) * ((m.a:ℂ) ^ 2)) * (r.p₂ 1:ℂ)) * w)) - ((((12 * (t ^ 2)) * (m.a:ℂ)) * (r.p₂ 2:ℂ)) * (w ^ 2))) - (((2 * (r.K₀:ℂ)) * ((m.a:ℂ) ^ 2)) * (w ^ 2))) + ((((8 * g.U) * ((m.a:ℂ) ^ 2)) * t) * w)) + ((6 * ((m.a:ℂ) ^ 3)) * (r.f₃ 0:ℂ))) - ((16 * ((m.a:ℂ) ^ 3)) * (r.m₂ 0:ℂ))) - (18 * ((m.a:ℂ) ^ 3))) - (((6 * ((m.a:ℂ) ^ 2)) * (r.f₃ 1:ℂ)) * w)) + (((2 * ((m.a:ℂ) ^ 2)) * (m.lam:ℂ)) * (w ^ 2))) + (((18 * ((m.a:ℂ) ^ 2)) * (r.m₂ 1:ℂ)) * w)) + (((3 * ((m.a:ℂ) ^ 2)) * (r.p₂ 1:ℂ)) * w)) + (((6 * (m.a:ℂ)) * (r.f₃ 2:ℂ)) * (w ^ 2))) - (((20 * (m.a:ℂ)) * (r.m₂ 2:ℂ)) * (w ^ 2))) - (((6 * (m.a:ℂ)) * (r.p₂ 2:ℂ)) * (w ^ 2))) - ((6 * (r.f₃ 3:ℂ)) * (w ^ 3)))) = 0 := by
  have r0 := (g.zeros r nw ok rowH tiny).2
  have z := inferred (g.nz r nw) r0 exprHarborH checkHarborH
  change (((2:ℕ):ℂ) * ((((((((((((((((((((((-((48:ℕ):ℂ)) * ((t ^ 2) ^ 2)) * ((m.a:ℂ) ^ 3)) + (((((((20:ℕ):ℂ) * (t ^ 2)) * g.U) * ((m.a:ℂ) ^ 2)) * t) * w)) + ((((((4:ℕ):ℂ) * (t ^ 2)) * g.T) * ((m.a:ℂ) ^ 2)) * (w ^ 2))) - ((((72:ℕ):ℂ) * (t ^ 2)) * ((m.a:ℂ) ^ 3))) + ((((((4:ℕ):ℂ) * (t ^ 2)) * ((m.a:ℂ) ^ 2)) * (m.lam:ℂ)) * (w ^ 2))) + ((((((6:ℕ):ℂ) * (t ^ 2)) * ((m.a:ℂ) ^ 2)) * (r.p₂ 1:ℂ)) * w)) - ((((((12:ℕ):ℂ) * (t ^ 2)) * (m.a:ℂ)) * (r.p₂ 2:ℂ)) * (w ^ 2))) - (((((2:ℕ):ℂ) * (r.K₀:ℂ)) * ((m.a:ℂ) ^ 2)) * (w ^ 2))) + ((((((8:ℕ):ℂ) * g.U) * ((m.a:ℂ) ^ 2)) * t) * w)) + ((((6:ℕ):ℂ) * ((m.a:ℂ) ^ 3)) * (r.f₃ 0:ℂ))) - ((((16:ℕ):ℂ) * ((m.a:ℂ) ^ 3)) * (r.m₂ 0:ℂ))) - (((18:ℕ):ℂ) * ((m.a:ℂ) ^ 3))) - (((((6:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * (r.f₃ 1:ℂ)) * w)) + (((((2:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * (m.lam:ℂ)) * (w ^ 2))) + (((((18:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * (r.m₂ 1:ℂ)) * w)) + (((((3:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * (r.p₂ 1:ℂ)) * w)) + (((((6:ℕ):ℂ) * (m.a:ℂ)) * (r.f₃ 2:ℂ)) * (w ^ 2))) - (((((20:ℕ):ℂ) * (m.a:ℂ)) * (r.m₂ 2:ℂ)) * (w ^ 2))) - (((((6:ℕ):ℂ) * (m.a:ℂ)) * (r.p₂ 2:ℂ)) * (w ^ 2))) - ((((6:ℕ):ℂ) * (r.f₃ 3:ℂ)) * (w ^ 3)))) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FastGe
