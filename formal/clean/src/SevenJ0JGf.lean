import RulesGf
import RawJGe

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


noncomputable def exprSevenJ0J : Term55 := (.div (.mul (.neg (.lit 3)) (.sub (.mul (.lit 4096) (.sub (.sub (.sub (.add (.mul (.lit 6) (.atom 8)) (.div (.mul (.mul (.lit 6) (.atom 10)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.mul (.lit 18) (.atom 5))) (.div (.mul (.mul (.lit 18) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.mul (.lit 3) (.atom 4)) (.pow (.atom 2) 2)) (.atom 0)))) (.lit 24363))) (.lit 256))
noncomputable def remSevenJ0J : Term55 := (.add (.mul (.lit 87) (.pow (.atom 1) 2)) (.div (.lit 16779) (.lit 32)))
noncomputable def diffSevenJ0J : Term55 := (.sub (.pow (.atom 1) 2) (.div (.lit 1) (.lit 32)))
noncomputable def normSevenJ0J : Term55 := (.div (.lit 1) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2)))

theorem checkSevenJ0J : zeroCheck ((runCode exprSevenJ0J).plus
    (revised (Dual.expand (atoms ruleSevenunit) rowJ).val normSevenJ0J diffSevenJ0J remSevenJ0J).neg)=true :=
  by decide +kernel

theorem readSevenJ0J (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenunit) (e : t^2=(1 / 32))
    (tiny : Reduces O (k h*source h r rowJ) 0) :
    (((-3) * ((4096 * (cf m r w)) - 24363)) / 256) = 0 := by
  have v := (g.zeros r nw ok rowJ tiny).1
  have red := revised_zero (g.nz r nw) v normSevenJ0J diffSevenJ0J remSevenJ0J (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenJ0J checkSevenJ0J
  change (((-((3:ℕ):ℂ)) * ((((4096:ℕ):ℂ) * (((((((6:ℕ):ℂ) * (r.f₃ 0:ℂ)) + (((((6:ℕ):ℂ) * (r.f₃ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((18:ℕ):ℂ) * (r.m₂ 0:ℂ))) - (((((18:ℕ):ℂ) * (r.m₂ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((((3:ℕ):ℂ) * (r.K₀:ℂ)) * (w ^ 2)) / (m.a:ℂ)))) - ((24363:ℕ):ℂ))) / ((256:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastGf
