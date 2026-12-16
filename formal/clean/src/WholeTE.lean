import RulesTE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTE
open FaceZ





open Time0s Time0t EndW0r FastGe
variable {w x t : ℂ} {r : Remaining}


noncomputable def coefR : Term55 := (.mul (.mul (.mul (.lit 6) (.atom 0)) (.atom 2)) (.sub (.add (.sub (.add (.mul (.mul (.lit 32) (.pow (.pow (.atom 1) 2) 2)) (.atom 0)) (.mul (.mul (.mul (.lit 24) (.pow (.atom 1) 2)) (.add (.add (.sub (.atom 18) (.div (.mul (.pow (.atom 2) 2) (.atom 20)) (.pow (.atom 0) 2))) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.atom 0))) (.lit 1))) (.atom 0))) (.mul (.mul (.lit 151) (.pow (.atom 1) 2)) (.atom 0))) (.mul (.mul (.mul (.lit 40) (.pow (.atom 1) 2)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.lit 3) (.atom 0))))
noncomputable def coefH : Term55 := (.sub (.mul (.mul (.mul (.mul (.lit 24) (.atom 0)) (.atom 1)) (.atom 2)) (.add (.sub (.add (.add (.sub (.atom 18) (.div (.mul (.pow (.atom 2) 2) (.atom 20)) (.pow (.atom 0) 2))) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.atom 0))) (.lit 1)) (.lit 3)) (.mul (.lit 12) (.pow (.atom 1) 2)))) (.mul (.mul (.mul (.lit 48) (.atom 3)) (.atom 1)) (.pow (.atom 2) 3)))
noncomputable def forced : Term55 := (.mul (.mul (.mul (.mul (.lit 36) (.pow (.atom 0) 4)) (.atom 1)) (.atom 2)) (.add (.mul (.sub (.lit 1) (.mul (.lit 2) (.pow (.atom 1) 2))) (.add (.add (.sub (.atom 18) (.div (.mul (.pow (.atom 2) 2) (.atom 20)) (.pow (.atom 0) 2))) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.atom 0))) (.lit 1))) (.lit 1)))

noncomputable def mixTE : PackT.Data :=
  (((Dual.expand (atoms atOne) rowG).rate.plus
    ((runCode coefR).mul (Dual.expand (atoms atOne) rowR).rate).neg).plus
    ((runCode coefH).mul (Dual.expand (atoms atOne) rowH).rate).neg)

theorem checked : zeroCheck ((runCode forced).plus mixTE.neg)=true := by decide +kernel

theorem force (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) atOne)
    (rr : Reduces O (k h*source h r rowR) 0)
    (hh : Reduces O (k h*source h r rowH) 0)
    (gg : Reduces O (k h*source h r rowG) 0) :
    ((((36 * ((m.a:ℂ) ^ 4)) * t) * w) * (((1 - (2 * (t ^ 2))) * ((((r.p₂ 0:ℂ) - (((w ^ 2) * (r.p₂ 2:ℂ)) / ((m.a:ℂ) ^ 2))) + (((w ^ 2) * (m.lam:ℂ)) / (m.a:ℂ))) + 1)) + 1)) = 0 := by
  have n := g.nz r nw
  have hr := (eval_spec _ n coefR).mul (g.zeros r nw ok rowR rr).2
  have hh' := (eval_spec _ n coefH).mul (g.zeros r nw ok rowH hh).2
  have z : Correct (g.σ r) 0 mixTE := by
    have hz := ((g.zeros r nw ok rowG gg).2.plus hr.neg).plus hh'.neg
    rw [mul_zero,mul_zero,neg_zero,add_zero,add_zero] at hz
    exact hz
  have u := inferred n z forced checked
  change ((((((36:ℕ):ℂ) * ((m.a:ℂ) ^ 4)) * t) * w) * (((((1:ℕ):ℂ) - (((2:ℕ):ℂ) * (t ^ 2))) * ((((r.p₂ 0:ℂ) - (((w ^ 2) * (r.p₂ 2:ℂ)) / ((m.a:ℂ) ^ 2))) + (((w ^ 2) * (m.lam:ℂ)) / (m.a:ℂ))) + ((1:ℕ):ℂ))) + ((1:ℕ):ℂ))) = 0 at u
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using u

end CommonTE
end QSR.Integration.Ord.AxisField.Lower
