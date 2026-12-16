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


noncomputable def exprTwoUnitR : Term55 := (.div (.neg (.sub (.add (.add (.add (.mul (.lit 63) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.mul (.lit 28) (.div (.mul (.neg (.atom 3)) (.pow (.atom 2) 2)) (.atom 0)))) (.mul (.lit 252) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.lit 56) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))) (.lit 216))) (.lit 9))
noncomputable def remTwoUnitR : Term55 := (.div (.sub (.add (.sub (.sub (.add (.mul (.mul (.mul (.mul (.lit 336) (.atom 12)) (.atom 0)) (.atom 1)) (.atom 2)) (.mul (.mul (.mul (.lit 56) (.atom 13)) (.atom 0)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 432) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))) (.mul (.lit 216) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.lit 35) (.atom 0)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 126) (.atom 20)) (.pow (.atom 2) 2))) (.mul (.lit 9) (.pow (.atom 0) 2)))
noncomputable def diffTwoUnitR : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))
noncomputable def normTwoUnitR : Term55 := (.div (.atom 1) (.pow (.atom 0) 2))

theorem checkTwoUnitR : zeroCheck ((runCode exprTwoUnitR).plus
    (revised (Dual.expand (atoms ruleTwounit) rowR).rate normTwoUnitR diffTwoUnitR remTwoUnitR).neg)=true :=
  by decide +kernel

theorem readTwoUnitR (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwounit) (e : t^2=(-1))
    (tiny : Reduces O (k h*source h r rowR) 0) :
    ((-(((((63 * (cb m r w)) + (28 * (cl m w))) + (252 * (cu g))) + (56 * (cv g))) - 216)) / 9) = 0 := by
  have v := (g.zeros r nw ok rowR tiny).2
  have red := revised_zero (g.nz r nw) v normTwoUnitR diffTwoUnitR remTwoUnitR (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoUnitR checkTwoUnitR
  change ((-(((((((63:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) + (((28:ℕ):ℂ) * (((-(m.lam:ℂ)) * (w ^ 2)) / (m.a:ℂ)))) + (((252:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + (((56:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) - ((216:ℕ):ℂ))) / ((9:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
