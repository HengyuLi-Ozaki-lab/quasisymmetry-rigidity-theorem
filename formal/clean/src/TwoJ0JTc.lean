import RulesTc
import RawJGe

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


noncomputable def exprTwoJ0J : Term55 := (.mul (.lit 48) (.sub (.sub (.mul (.lit 6) (.div (.mul (.atom 2) (.add (.sub (.atom 9) (.mul (.lit 3) (.atom 6))) (.div (.mul (.pow (.atom 2) 2) (.atom 11)) (.pow (.atom 0) 2)))) (.atom 0))) (.sub (.sub (.sub (.add (.mul (.lit 6) (.atom 8)) (.div (.mul (.mul (.lit 6) (.atom 10)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.mul (.lit 18) (.atom 5))) (.div (.mul (.mul (.lit 18) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.mul (.lit 3) (.atom 4)) (.pow (.atom 2) 2)) (.atom 0)))) (.lit 6)))
noncomputable def remTwoJ0J : Term55 := (.div (.add (.sub (.sub (.mul (.mul (.neg (.lit 144)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2)) (.mul (.lit 304) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.lit 60) (.atom 0)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 120) (.atom 20)) (.pow (.atom 2) 2))) (.pow (.atom 0) 2))
noncomputable def diffTwoJ0J : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))
noncomputable def normTwoJ0J : Term55 := (.div (.lit 1) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2)))

theorem checkTwoJ0J : zeroCheck ((runCode exprTwoJ0J).plus
    (revised (Dual.expand (atoms ruleTwounit) rowJ).val normTwoJ0J diffTwoJ0J remTwoJ0J).neg)=true :=
  by decide +kernel

theorem readTwoJ0J (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwounit) (e : t^2=(-1))
    (tiny : Reduces O (k h*source h r rowJ) 0) :
    (48 * (((6 * (cd m r w)) - (cf m r w)) - 6)) = 0 := by
  have v := (g.zeros r nw ok rowJ tiny).1
  have red := revised_zero (g.nz r nw) v normTwoJ0J diffTwoJ0J remTwoJ0J (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoJ0J checkTwoJ0J
  change (((48:ℕ):ℂ) * (((((6:ℕ):ℂ) * ((w * (((r.f₃ 1:ℂ) - (((3:ℕ):ℂ) * (r.m₂ 1:ℂ))) + (((w ^ 2) * (r.f₃ 3:ℂ)) / ((m.a:ℂ) ^ 2)))) / (m.a:ℂ))) - (((((((6:ℕ):ℂ) * (r.f₃ 0:ℂ)) + (((((6:ℕ):ℂ) * (r.f₃ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((18:ℕ):ℂ) * (r.m₂ 0:ℂ))) - (((((18:ℕ):ℂ) * (r.m₂ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((((3:ℕ):ℂ) * (r.K₀:ℂ)) * (w ^ 2)) / (m.a:ℂ)))) - ((6:ℕ):ℂ)))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
