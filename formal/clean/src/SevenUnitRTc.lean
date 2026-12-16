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


noncomputable def exprSevenUnitR : Term55 := (.div (.add (.sub (.add (.sub (.mul (.lit 5248) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.mul (.lit 1025) (.div (.mul (.neg (.atom 3)) (.pow (.atom 2) 2)) (.atom 0)))) (.mul (.lit 295200) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.lit 2050) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))) (.lit 8608)) (.lit 25600))
noncomputable def remSevenUnitR : Term55 := (.div (.sub (.add (.add (.sub (.sub (.mul (.mul (.mul (.mul (.lit 32800) (.atom 12)) (.atom 0)) (.atom 1)) (.atom 2)) (.mul (.mul (.mul (.lit 2050) (.atom 13)) (.atom 0)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 24320) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))) (.mul (.lit 8608) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.lit 6273) (.atom 0)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 10496) (.atom 20)) (.pow (.atom 2) 2))) (.mul (.lit 800) (.pow (.atom 0) 2)))
noncomputable def diffSevenUnitR : Term55 := (.sub (.pow (.atom 1) 2) (.div (.lit 1) (.lit 32)))
noncomputable def normSevenUnitR : Term55 := (.div (.atom 1) (.pow (.atom 0) 2))

theorem checkSevenUnitR : zeroCheck ((runCode exprSevenUnitR).plus
    (revised (Dual.expand (atoms ruleSevenunit) rowR).rate normSevenUnitR diffSevenUnitR remSevenUnitR).neg)=true :=
  by decide +kernel

theorem readSevenUnitR (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenunit) (e : t^2=(1 / 32))
    (tiny : Reduces O (k h*source h r rowR) 0) :
    ((((((5248 * (cb m r w)) - (1025 * (cl m w))) + (295200 * (cu g))) - (2050 * (cv g))) + 8608) / 25600) = 0 := by
  have v := (g.zeros r nw ok rowR tiny).2
  have red := revised_zero (g.nz r nw) v normSevenUnitR diffSevenUnitR remSevenUnitR (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenUnitR checkSevenUnitR
  change ((((((((5248:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((1025:ℕ):ℂ) * (((-(m.lam:ℂ)) * (w ^ 2)) / (m.a:ℂ)))) + (((295200:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) - (((2050:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) + ((8608:ℕ):ℂ)) / ((25600:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
