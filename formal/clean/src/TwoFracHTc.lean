import RulesTc
import RawHGe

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


noncomputable def exprTwoFracH : Term55 := (.div (.mul (.lit 4) (.add (.sub (.add (.sub (.mul (.mul (.neg (.lit 27)) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.atom 14)) (.mul (.lit 9) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.mul (.lit 21) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.pow (.atom 14) 2))) (.mul (.mul (.lit 11) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.lit 4) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))))) (.lit 3))
noncomputable def remTwoFracH : Term55 := (.div (.sub (.add (.sub (.add (.mul (.mul (.mul (.mul (.lit 96) (.atom 12)) (.atom 1)) (.atom 2)) (.atom 14)) (.mul (.mul (.mul (.lit 24) (.atom 12)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.lit 96) (.atom 13)) (.pow (.atom 2) 2)) (.pow (.atom 14) 2))) (.mul (.mul (.mul (.lit 56) (.atom 13)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.lit 24) (.atom 13)) (.pow (.atom 2) 2))) (.mul (.lit 3) (.atom 0)))
noncomputable def diffTwoFracH : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))
noncomputable def normTwoFracH : Term55 := (.div (.lit 1) (.pow (.atom 0) 3))

theorem checkTwoFracH : zeroCheck ((runCode exprTwoFracH).plus
    (revised (Dual.expand (atoms ruleTwofrac) rowH).rate normTwoFracH diffTwoFracH remTwoFracH).neg)=true :=
  by decide +kernel

theorem readTwoFracH (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwofrac) (e : t^2=(-1))
    (tiny : Reduces O (k h*source h r rowH) 0) :
    ((4 * (((((((-27) * (cu g)) * g.d) - (9 * (cu g))) + ((21 * (cv g)) * (g.d ^ 2))) - ((11 * (cv g)) * g.d)) + (4 * (cv g)))) / 3) = 0 := by
  have v := (g.zeros r nw ok rowH tiny).2
  have red := revised_zero (g.nz r nw) v normTwoFracH diffTwoFracH remTwoFracH (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoFracH checkTwoFracH
  change ((((4:ℕ):ℂ) * (((((((-((27:ℕ):ℂ)) * (((t * g.U) * w) / (m.a:ℂ))) * g.d) - (((9:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((21:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) - ((((11:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) + (((4:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((3:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
