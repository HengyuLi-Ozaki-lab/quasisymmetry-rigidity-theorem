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


noncomputable def exprSevenUnitJ : Term55 := (.div (.mul (.lit 3) (.sub (.add (.add (.add (.sub (.add (.mul (.lit 171000) (.div (.mul (.neg (.atom 4)) (.pow (.atom 2) 2)) (.atom 0))) (.mul (.lit 149504) (.sub (.sub (.sub (.add (.mul (.lit 6) (.atom 8)) (.div (.mul (.mul (.lit 6) (.atom 10)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.mul (.lit 18) (.atom 5))) (.div (.mul (.mul (.lit 18) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.mul (.lit 3) (.atom 4)) (.pow (.atom 2) 2)) (.atom 0))))) (.mul (.lit 280925) (.div (.mul (.neg (.atom 3)) (.pow (.atom 2) 2)) (.atom 0)))) (.mul (.lit 149504) (.add (.sub (.mul (.lit 2) (.atom 5)) (.div (.mul (.mul (.lit 2) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.sub (.atom 4) (.atom 3)) (.pow (.atom 2) 2)) (.atom 0))))) (.mul (.lit 11436000) (.div (.mul (.mul (.atom 1) (.atom 12)) (.atom 2)) (.atom 0)))) (.mul (.lit 434900) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.atom 0)))) (.lit 5687980))) (.lit 102400))
noncomputable def remSevenUnitJ : Term55 := (.div (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.add (.add (.sub (.mul (.mul (.mul (.neg (.lit 1410024)) (.atom 4)) (.atom 0)) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.mul (.lit 4377600) (.atom 12)) (.atom 0)) (.pow (.atom 1) 3)) (.atom 2))) (.mul (.mul (.mul (.mul (.lit 746400) (.atom 12)) (.atom 0)) (.atom 1)) (.atom 2))) (.mul (.mul (.mul (.mul (.lit 777600) (.atom 13)) (.atom 0)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 1304700) (.atom 13)) (.atom 0)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 2691072) (.pow (.atom 0) 2)) (.atom 8))) (.mul (.mul (.lit 7176192) (.pow (.atom 0) 2)) (.atom 5))) (.mul (.mul (.lit 7151616) (.pow (.atom 0) 2)) (.pow (.atom 1) 4))) (.mul (.mul (.lit 23409984) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))) (.mul (.lit 17063940) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.mul (.lit 3434400) (.atom 0)) (.atom 3)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 394263) (.atom 0)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 2691072) (.atom 10)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 8970240) (.atom 7)) (.pow (.atom 2) 2))) (.mul (.lit 3200) (.pow (.atom 0) 2)))
noncomputable def diffSevenUnitJ : Term55 := (.sub (.pow (.atom 1) 2) (.div (.lit 1) (.lit 32)))
noncomputable def normSevenUnitJ : Term55 := (.div (.atom 1) (.pow (.atom 0) 3))

theorem checkSevenUnitJ : zeroCheck ((runCode exprSevenUnitJ).plus
    (revised (Dual.expand (atoms ruleSevenunit) rowJ).rate normSevenUnitJ diffSevenUnitJ remSevenUnitJ).neg)=true :=
  by decide +kernel

theorem readSevenUnitJ (r : Remaining) (g : Position h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenunit) (e : t^2=(1 / 32))
    (tiny : Reduces O (k h*source h r rowJ) 0) :
    ((3 * (((((((171000 * (cc m r w)) + (149504 * (cf m r w))) - (280925 * (cl m w))) + (149504 * (cm m r w))) + (11436000 * (cu g))) + (434900 * (cv g))) - 5687980)) / 102400) = 0 := by
  have v := (g.zeros r nw ok rowJ tiny).2
  have red := revised_zero (g.nz r nw) v normSevenUnitJ diffSevenUnitJ remSevenUnitJ (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenUnitJ checkSevenUnitJ
  change ((((3:ℕ):ℂ) * (((((((((171000:ℕ):ℂ) * (((-(r.K₀:ℂ)) * (w ^ 2)) / (m.a:ℂ))) + (((149504:ℕ):ℂ) * (((((((6:ℕ):ℂ) * (r.f₃ 0:ℂ)) + (((((6:ℕ):ℂ) * (r.f₃ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((18:ℕ):ℂ) * (r.m₂ 0:ℂ))) - (((((18:ℕ):ℂ) * (r.m₂ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) - (((((3:ℕ):ℂ) * (r.K₀:ℂ)) * (w ^ 2)) / (m.a:ℂ))))) - (((280925:ℕ):ℂ) * (((-(m.lam:ℂ)) * (w ^ 2)) / (m.a:ℂ)))) + (((149504:ℕ):ℂ) * (((((2:ℕ):ℂ) * (r.m₂ 0:ℂ)) - (((((2:ℕ):ℂ) * (r.m₂ 2:ℂ)) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) + ((((r.K₀:ℂ) - (m.lam:ℂ)) * (w ^ 2)) / (m.a:ℂ))))) + (((11436000:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + (((434900:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) - ((5687980:ℕ):ℂ))) / ((102400:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastGf
