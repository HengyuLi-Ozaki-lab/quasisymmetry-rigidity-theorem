import RulesGf
import RawRGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


noncomputable def exprTwoUnitR : Term55 := (.div (.mul (.neg (.lit 2)) (.sub (.add (.add (.mul (.lit 14) (.div (.mul (.neg (.atom 3)) (.pow (.atom 2) 2)) (.atom 0))) (.mul (.lit 126) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.lit 28) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))) (.lit 1305))) (.lit 9))
noncomputable def remTwoUnitR : Term55 := (.div (.sub (.sub (.sub (.add (.mul (.mul (.mul (.lit 336) (.atom 12)) (.atom 1)) (.atom 2)) (.mul (.mul (.lit 56) (.atom 13)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 432) (.atom 0)) (.pow (.atom 1) 2))) (.mul (.lit 2610) (.atom 0))) (.mul (.mul (.lit 28) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.lit 9) (.atom 0)))
noncomputable def diffTwoUnitR : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))
noncomputable def normTwoUnitR : Term55 := (.div (.atom 1) (.pow (.atom 0) 2))

theorem checkTwoUnitR : zeroCheck ((runCode exprTwoUnitR).plus
    (revised (Dual.expand (atoms ruleTwounit) rowR).rate normTwoUnitR diffTwoUnitR remTwoUnitR).neg)=true :=
  by decide +kernel

theorem readTwoUnitR (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwounit) (e : t^2=(-1))
    (tiny : Reduces O (k h*source h r rowR) 0) :
    (((-2) * ((((14 * (cl m w)) + (126 * (cu g))) + (28 * (cv g))) - 1305)) / 9) = 0 := by
  have v := (g.zeros r nw ok rowR tiny).2
  have red := revised_zero (g.nz r nw) v normTwoUnitR diffTwoUnitR remTwoUnitR (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoUnitR checkTwoUnitR
  change (((-((2:ℕ):ℂ)) * ((((((14:ℕ):ℂ) * (((-(m.lam:ℂ)) * (w ^ 2)) / (m.a:ℂ))) + (((126:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + (((28:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) - ((1305:ℕ):ℂ))) / ((9:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastGf
