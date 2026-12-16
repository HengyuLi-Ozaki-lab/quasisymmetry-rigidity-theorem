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


noncomputable def exprSevenUnitH : Term55 := (.div (.sub (.add (.sub (.add (.add (.add (.sub (.mul (.lit 33000) (.div (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.lit 2) (.atom 20))) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.mul (.lit 153600) (.div (.mul (.atom 2) (.add (.sub (.atom 9) (.mul (.lit 3) (.atom 6))) (.div (.mul (.pow (.atom 2) 2) (.atom 11)) (.pow (.atom 0) 2)))) (.atom 0)))) (.mul (.lit 25600) (.sub (.sub (.sub (.add (.mul (.lit 6) (.atom 8)) (.div (.mul (.mul (.lit 6) (.atom 10)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.mul (.lit 18) (.atom 5))) (.div (.mul (.mul (.lit 18) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.mul (.lit 3) (.atom 4)) (.pow (.atom 2) 2)) (.atom 0))))) (.mul (.lit 36025) (.div (.mul (.neg (.atom 3)) (.pow (.atom 2) 2)) (.atom 0)))) (.mul (.lit 25600) (.add (.sub (.mul (.lit 2) (.atom 5)) (.div (.mul (.mul (.lit 2) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.sub (.atom 4) (.atom 3)) (.pow (.atom 2) 2)) (.atom 0))))) (.mul (.lit 276000) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.lit 7250) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))) (.lit 135066)) (.lit 12800))
noncomputable def remSevenUnitH : Term55 := (.div (.add (.sub (.sub (.add (.sub (.mul (.mul (.mul (.mul (.lit 8800) (.atom 12)) (.atom 0)) (.atom 1)) (.atom 2)) (.mul (.mul (.mul (.lit 7150) (.atom 13)) (.atom 0)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 9984) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))) (.mul (.lit 5466) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.lit 7825) (.atom 0)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 8400) (.atom 20)) (.pow (.atom 2) 2))) (.mul (.lit 400) (.pow (.atom 0) 2)))
noncomputable def diffSevenUnitH : Term55 := (.sub (.pow (.atom 1) 2) (.div (.lit 1) (.lit 32)))
noncomputable def normSevenUnitH : Term55 := (.div (.lit 1) (.pow (.atom 0) 3))

theorem checkSevenUnitH : zeroCheck ((runCode exprSevenUnitH).plus
    (revised (Dual.expand (atoms ruleSevenunit) rowH).rate normSevenUnitH diffSevenUnitH remSevenUnitH).neg)=true :=
  by decide +kernel

theorem readSevenUnitH (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenunit) (e : t^2=(1 / 32))
    (tiny : Reduces O (k h*source h r rowH) 0) :
    (((((((((33000 * (cb m r w)) - (153600 * (cd m r w))) + (25600 * (cf m r w))) + (36025 * (cl m w))) + (25600 * (cm m r w))) - (276000 * (cu g))) + (7250 * (cv g))) - 135066) / 12800) = 0 := by
  have v := (g.zeros r nw ok rowH tiny).2
  have red := revised_zero (g.nz r nw) v normSevenUnitH diffSevenUnitH remSevenUnitH (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenUnitH checkSevenUnitH
  change (((((((((((33000:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((153600:ℕ):ℂ) * ((w * (((r.f₃ 1:ℂ) - (((3:ℕ):ℂ) * (r.m₂ 1:ℂ))) + (((w ^ 2) * (r.f₃ 3:ℂ)) / ((m.a:ℂ) ^ 2)))) / (m.a:ℂ)))) + (((25600:ℕ):ℂ) * (((((((6:ℕ):ℂ) * (r.f₃ 0:ℂ)) + (((((6:ℕ):ℂ) * (r.f₃ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((18:ℕ):ℂ) * (r.m₂ 0:ℂ))) - (((((18:ℕ):ℂ) * (r.m₂ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((((3:ℕ):ℂ) * (r.K₀:ℂ)) * (w ^ 2)) / (m.a:ℂ))))) + (((36025:ℕ):ℂ) * (((-(m.lam:ℂ)) * (w ^ 2)) / (m.a:ℂ)))) + (((25600:ℕ):ℂ) * (((((2:ℕ):ℂ) * (r.m₂ 0:ℂ)) - (((((2:ℕ):ℂ) * (r.m₂ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) + ((((r.K₀:ℂ) - (m.lam:ℂ)) * (w ^ 2)) / (m.a:ℂ))))) - (((276000:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + (((7250:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) - ((135066:ℕ):ℂ)) / ((12800:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastTc
