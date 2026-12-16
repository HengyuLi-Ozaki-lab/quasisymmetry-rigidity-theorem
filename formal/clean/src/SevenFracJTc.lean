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


noncomputable def exprSevenFracJ : Term55 := (.div (.mul (.lit 3) (.add (.add (.add (.sub (.add (.sub (.add (.mul (.mul (.neg (.lit 3456)) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.mul (.mul (.mul (.lit 384) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.mul (.lit 144) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))) (.mul (.mul (.lit 1440) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0))) (.atom 14))) (.mul (.lit 22584) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.mul (.lit 128) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.pow (.atom 14) 2))) (.mul (.mul (.lit 1620) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))) (.atom 14))) (.mul (.lit 705) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0))))) (.lit 256))
noncomputable def remSevenFracJ : Term55 := (.div (.add (.sub (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.sub (.mul (.mul (.mul (.mul (.mul (.lit 3072) (.atom 12)) (.pow (.atom 0) 2)) (.pow (.atom 1) 3)) (.atom 2)) (.atom 14)) (.mul (.mul (.mul (.mul (.lit 12288) (.atom 12)) (.pow (.atom 0) 2)) (.pow (.atom 1) 3)) (.atom 2))) (.mul (.mul (.mul (.mul (.mul (.lit 4320) (.atom 12)) (.pow (.atom 0) 2)) (.atom 1)) (.atom 2)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 16872) (.atom 12)) (.pow (.atom 0) 2)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.atom 12)) (.atom 0)) (.atom 3)) (.atom 1)) (.pow (.atom 2) 3))) (.mul (.mul (.mul (.mul (.lit 2304) (.atom 12)) (.atom 20)) (.atom 1)) (.pow (.atom 2) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 1920) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 2784) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 384) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.pow (.atom 14) 2))) (.mul (.mul (.mul (.mul (.lit 4860) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.atom 14))) (.mul (.mul (.mul (.lit 2115) (.atom 13)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.atom 13)) (.atom 0)) (.atom 3)) (.pow (.atom 2) 4)) (.atom 14))) (.mul (.mul (.mul (.mul (.lit 432) (.atom 13)) (.atom 0)) (.atom 3)) (.pow (.atom 2) 4))) (.mul (.mul (.mul (.mul (.lit 2304) (.atom 13)) (.atom 20)) (.pow (.atom 2) 4)) (.atom 14))) (.mul (.mul (.mul (.lit 864) (.atom 13)) (.atom 20)) (.pow (.atom 2) 4))) (.mul (.lit 8) (.pow (.atom 0) 3)))
noncomputable def diffSevenFracJ : Term55 := (.sub (.pow (.atom 1) 2) (.div (.lit 1) (.lit 32)))
noncomputable def normSevenFracJ : Term55 := (.div (.atom 1) (.pow (.atom 0) 3))

theorem checkSevenFracJ : zeroCheck ((runCode exprSevenFracJ).plus
    (revised (Dual.expand (atoms ruleSevenfrac) rowJ).rate normSevenFracJ diffSevenFracJ remSevenFracJ).neg)=true :=
  by decide +kernel

theorem readSevenFracJ (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenfrac) (e : t^2=(1 / 32))
    (tiny : Reduces O (k h*source h r rowJ) 0) :
    ((3 * ((((((((((-3456) * (cb m r w)) * (cu g)) + (((384 * (cb m r w)) * (cv g)) * g.d)) - ((144 * (cb m r w)) * (cv g))) + ((1440 * (cu g)) * g.d)) - (22584 * (cu g))) + ((128 * (cv g)) * (g.d ^ 2))) + ((1620 * (cv g)) * g.d)) + (705 * (cv g)))) / 256) = 0 := by
  have v := (g.zeros r nw ok rowJ tiny).2
  have red := revised_zero (g.nz r nw) v normSevenFracJ diffSevenFracJ remSevenFracJ (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenFracJ checkSevenFracJ
  change ((((3:ℕ):ℂ) * ((((((((((-((3456:ℕ):ℂ)) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * (((t * g.U) * w) / (m.a:ℂ))) + (((((384:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - ((((144:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) + ((((1440:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ))) * g.d)) - (((22584:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((128:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) + ((((1620:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) + (((705:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((256:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
