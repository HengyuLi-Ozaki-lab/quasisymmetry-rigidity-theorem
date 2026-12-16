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


noncomputable def exprSevenFracH : Term55 := (.div (.neg (.add (.sub (.add (.add (.mul (.mul (.lit 96) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.atom 14)) (.mul (.lit 648) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.mul (.lit 160) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.pow (.atom 14) 2))) (.mul (.mul (.lit 132) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.lit 9) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))))) (.lit 32))
noncomputable def remSevenFracH : Term55 := (.div (.sub (.add (.sub (.add (.mul (.mul (.mul (.mul (.lit 64) (.atom 12)) (.atom 1)) (.atom 2)) (.atom 14)) (.mul (.mul (.mul (.lit 16) (.atom 12)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.lit 64) (.atom 13)) (.pow (.atom 2) 2)) (.pow (.atom 14) 2))) (.mul (.mul (.mul (.lit 8) (.atom 13)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.lit 27) (.atom 13)) (.pow (.atom 2) 2))) (.mul (.lit 2) (.atom 0)))
noncomputable def diffSevenFracH : Term55 := (.sub (.pow (.atom 1) 2) (.div (.lit 1) (.lit 32)))
noncomputable def normSevenFracH : Term55 := (.div (.lit 1) (.pow (.atom 0) 3))

theorem checkSevenFracH : zeroCheck ((runCode exprSevenFracH).plus
    (revised (Dual.expand (atoms ruleSevenfrac) rowH).rate normSevenFracH diffSevenFracH remSevenFracH).neg)=true :=
  by decide +kernel

theorem readSevenFracH (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenfrac) (e : t^2=(1 / 32))
    (tiny : Reduces O (k h*source h r rowH) 0) :
    ((-((((((96 * (cu g)) * g.d) + (648 * (cu g))) + ((160 * (cv g)) * (g.d ^ 2))) - ((132 * (cv g)) * g.d)) + (9 * (cv g)))) / 32) = 0 := by
  have v := (g.zeros r nw ok rowH tiny).2
  have red := revised_zero (g.nz r nw) v normSevenFracH diffSevenFracH remSevenFracH (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenFracH checkSevenFracH
  change ((-((((((((96:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ))) * g.d) + (((648:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((160:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) - ((((132:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) + (((9:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((32:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
