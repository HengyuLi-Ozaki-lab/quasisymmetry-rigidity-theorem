import RulesTc
import RawRGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


noncomputable def exprTwoFracR : Term55 := (.div (.mul (.mul (.neg (.lit 4)) (.sub (.atom 14) (.lit 3))) (.sub (.add (.mul (.neg (.lit 9)) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.mul (.mul (.lit 12) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.lit 10) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))))) (.lit 3))
noncomputable def remTwoFracR : Term55 := (.div (.add (.sub (.add (.add (.mul (.mul (.mul (.mul (.neg (.lit 48)) (.atom 12)) (.atom 1)) (.atom 2)) (.atom 14)) (.mul (.mul (.mul (.lit 144) (.atom 12)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.lit 48) (.atom 13)) (.pow (.atom 2) 2)) (.pow (.atom 14) 2))) (.mul (.mul (.mul (.lit 184) (.atom 13)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.lit 120) (.atom 13)) (.pow (.atom 2) 2))) (.mul (.lit 3) (.atom 0)))
noncomputable def diffTwoFracR : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))
noncomputable def normTwoFracR : Term55 := (.div (.atom 1) (.pow (.atom 0) 2))

theorem checkTwoFracR : zeroCheck ((runCode exprTwoFracR).plus
    (revised (Dual.expand (atoms ruleTwofrac) rowR).rate normTwoFracR diffTwoFracR remTwoFracR).neg)=true :=
  by decide +kernel

theorem readTwoFracR (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwofrac) (e : t^2=(-1))
    (tiny : Reduces O (k h*source h r rowR) 0) :
    ((((-4) * (g.d - 3)) * ((((-9) * (cu g)) + ((12 * (cv g)) * g.d)) - (10 * (cv g)))) / 3) = 0 := by
  have v := (g.zeros r nw ok rowR tiny).2
  have red := revised_zero (g.nz r nw) v normTwoFracR diffTwoFracR remTwoFracR (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoFracR checkTwoFracR
  change ((((-((4:ℕ):ℂ)) * (g.d - ((3:ℕ):ℂ))) * ((((-((9:ℕ):ℂ)) * (((t * g.U) * w) / (m.a:ℂ))) + ((((12:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - (((10:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((3:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
