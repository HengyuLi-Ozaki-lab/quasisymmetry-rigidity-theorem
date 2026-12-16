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


noncomputable def exprSevenFracR : Term55 := (.div (.mul (.sub (.atom 14) (.lit 3)) (.sub (.add (.mul (.neg (.lit 72)) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.mul (.mul (.lit 8) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.lit 3) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))))) (.lit 16))
noncomputable def remSevenFracR : Term55 := (.div (.add (.sub (.add (.add (.mul (.mul (.mul (.mul (.neg (.lit 16)) (.atom 12)) (.atom 1)) (.atom 2)) (.atom 14)) (.mul (.mul (.mul (.lit 48) (.atom 12)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.lit 16) (.atom 13)) (.pow (.atom 2) 2)) (.pow (.atom 14) 2))) (.mul (.mul (.mul (.lit 54) (.atom 13)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.lit 18) (.atom 13)) (.pow (.atom 2) 2))) (.atom 0))
noncomputable def diffSevenFracR : Term55 := (.sub (.pow (.atom 1) 2) (.div (.lit 1) (.lit 32)))
noncomputable def normSevenFracR : Term55 := (.div (.atom 1) (.pow (.atom 0) 2))

theorem checkSevenFracR : zeroCheck ((runCode exprSevenFracR).plus
    (revised (Dual.expand (atoms ruleSevenfrac) rowR).rate normSevenFracR diffSevenFracR remSevenFracR).neg)=true :=
  by decide +kernel

theorem readSevenFracR (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenfrac) (e : t^2=(1 / 32))
    (tiny : Reduces O (k h*source h r rowR) 0) :
    (((g.d - 3) * ((((-72) * (cu g)) + ((8 * (cv g)) * g.d)) - (3 * (cv g)))) / 16) = 0 := by
  have v := (g.zeros r nw ok rowR tiny).2
  have red := revised_zero (g.nz r nw) v normSevenFracR diffSevenFracR remSevenFracR (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenFracR checkSevenFracR
  change (((g.d - ((3:ℕ):ℂ)) * ((((-((72:ℕ):ℂ)) * (((t * g.U) * w) / (m.a:ℂ))) + ((((8:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - (((3:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((16:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
