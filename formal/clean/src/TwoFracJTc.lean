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


noncomputable def exprTwoFracJ : Term55 := (.mul (.neg (.lit 4)) (.sub (.sub (.add (.add (.add (.sub (.add (.mul (.mul (.neg (.lit 27)) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.mul (.mul (.mul (.lit 36) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.mul (.lit 30) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))) (.mul (.mul (.lit 36) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.atom 14))) (.mul (.lit 36) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.mul (.lit 12) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.pow (.atom 14) 2))) (.mul (.mul (.lit 20) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.lit 80) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))))
noncomputable def remTwoFracJ : Term55 := (.div (.add (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.mul (.mul (.mul (.mul (.mul (.lit 384) (.atom 12)) (.pow (.atom 0) 2)) (.pow (.atom 1) 3)) (.atom 2)) (.atom 14)) (.mul (.mul (.mul (.mul (.lit 480) (.atom 12)) (.pow (.atom 0) 2)) (.pow (.atom 1) 3)) (.atom 2))) (.mul (.mul (.mul (.mul (.mul (.lit 144) (.atom 12)) (.pow (.atom 0) 2)) (.atom 1)) (.atom 2)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 432) (.atom 12)) (.pow (.atom 0) 2)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.mul (.mul (.lit 144) (.atom 12)) (.atom 0)) (.atom 3)) (.atom 1)) (.pow (.atom 2) 3))) (.mul (.mul (.mul (.mul (.lit 288) (.atom 12)) (.atom 20)) (.atom 1)) (.pow (.atom 2) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 1120) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 576) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.pow (.atom 14) 2))) (.mul (.mul (.mul (.mul (.lit 80) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.mul (.lit 320) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 144) (.atom 13)) (.atom 0)) (.atom 3)) (.pow (.atom 2) 4)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 120) (.atom 13)) (.atom 0)) (.atom 3)) (.pow (.atom 2) 4))) (.mul (.mul (.mul (.mul (.lit 288) (.atom 13)) (.atom 20)) (.pow (.atom 2) 4)) (.atom 14))) (.mul (.mul (.mul (.lit 240) (.atom 13)) (.atom 20)) (.pow (.atom 2) 4))) (.pow (.atom 0) 3))
noncomputable def diffTwoFracJ : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))
noncomputable def normTwoFracJ : Term55 := (.div (.atom 1) (.pow (.atom 0) 3))

theorem checkTwoFracJ : zeroCheck ((runCode exprTwoFracJ).plus
    (revised (Dual.expand (atoms ruleTwofrac) rowJ).rate normTwoFracJ diffTwoFracJ remTwoFracJ).neg)=true :=
  by decide +kernel

theorem readTwoFracJ (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwofrac) (e : t^2=(-1))
    (tiny : Reduces O (k h*source h r rowJ) 0) :
    ((-4) * ((((((((((-27) * (cb m r w)) * (cu g)) + (((36 * (cb m r w)) * (cv g)) * g.d)) - ((30 * (cb m r w)) * (cv g))) + ((36 * (cu g)) * g.d)) + (36 * (cu g))) + ((12 * (cv g)) * (g.d ^ 2))) - ((20 * (cv g)) * g.d)) - (80 * (cv g)))) = 0 := by
  have v := (g.zeros r nw ok rowJ tiny).2
  have red := revised_zero (g.nz r nw) v normTwoFracJ diffTwoFracJ remTwoFracJ (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoFracJ checkTwoFracJ
  change ((-((4:ℕ):ℂ)) * ((((((((((-((27:ℕ):ℂ)) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * (((t * g.U) * w) / (m.a:ℂ))) + (((((36:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - ((((30:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) + ((((36:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ))) * g.d)) + (((36:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((12:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) - ((((20:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - (((80:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ)))))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
