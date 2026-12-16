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


noncomputable def ePreR : Term55 := (.add (.mul (.mul (.mul (.mul (.mul (.neg (.lit 4)) (.atom 0)) (.atom 2)) (.add (.mul (.lit 4) (.pow (.atom 1) 2)) (.lit 1))) (.sub (.atom 14) (.lit 3))) (.atom 12)) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 8) (.atom 0)) (.atom 1)) (.pow (.atom 2) 2)) (.sub (.atom 14) (.lit 3))) (.sub (.mul (.lit 2) (.atom 14)) (.lit 3))) (.atom 13)))

theorem checkPreR : zeroCheck ((runCode ePreR).plus
    (Dual.expand (atoms early) rowR).rate.neg)=true := by decide +kernel

theorem readPreR (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) early) (tiny : Reduces O (k h*source h r rowR) 0) :
    (((((((-4) * (m.a:ℂ)) * w) * ((4 * (t ^ 2)) + 1)) * (g.d - 3)) * g.U) + ((((((8 * (m.a:ℂ)) * t) * (w ^ 2)) * (g.d - 3)) * ((2 * g.d) - 3)) * g.T)) = 0 := by
  have r0 := (g.zeros r nw ok rowR tiny).2
  have z := inferred (g.nz r nw) r0 ePreR checkPreR
  change (((((((-((4:ℕ):ℂ)) * (m.a:ℂ)) * w) * ((((4:ℕ):ℂ) * (t ^ 2)) + ((1:ℕ):ℂ))) * (g.d - ((3:ℕ):ℂ))) * g.U) + ((((((((8:ℕ):ℂ) * (m.a:ℂ)) * t) * (w ^ 2)) * (g.d - ((3:ℕ):ℂ))) * ((((2:ℕ):ℂ) * g.d) - ((3:ℕ):ℂ))) * g.T)) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

noncomputable def ePreH : Term55 := (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) (.sub (.mul (.mul (.mul (.atom 1) (.atom 2)) (.add (.sub (.add (.mul (.mul (.lit 8) (.pow (.atom 1) 2)) (.atom 14)) (.mul (.lit 2) (.pow (.atom 1) 2))) (.atom 14)) (.lit 5))) (.atom 12)) (.mul (.mul (.mul (.pow (.atom 2) 2) (.atom 14)) (.sub (.add (.sub (.mul (.mul (.lit 8) (.pow (.atom 1) 2)) (.atom 14)) (.mul (.lit 10) (.pow (.atom 1) 2))) (.atom 14)) (.lit 1))) (.atom 13))))

theorem checkPreH : zeroCheck ((runCode ePreH).plus
    (Dual.expand (atoms early) rowH).rate.neg)=true := by decide +kernel

theorem readPreH (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) early) (tiny : Reduces O (k h*source h r rowH) 0) :
    ((4 * ((m.a:ℂ) ^ 2)) * ((((t * w) * (((((8 * (t ^ 2)) * g.d) + (2 * (t ^ 2))) - g.d) + 5)) * g.U) - ((((w ^ 2) * g.d) * (((((8 * (t ^ 2)) * g.d) - (10 * (t ^ 2))) + g.d) - 1)) * g.T))) = 0 := by
  have r0 := (g.zeros r nw ok rowH tiny).2
  have z := inferred (g.nz r nw) r0 ePreH checkPreH
  change ((((4:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * ((((t * w) * (((((((8:ℕ):ℂ) * (t ^ 2)) * g.d) + (((2:ℕ):ℂ) * (t ^ 2))) - g.d) + ((5:ℕ):ℂ))) * g.U) - ((((w ^ 2) * g.d) * (((((((8:ℕ):ℂ) * (t ^ 2)) * g.d) - (((10:ℕ):ℂ) * (t ^ 2))) + g.d) - ((1:ℕ):ℂ))) * g.T))) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end CommonTE
end QSR.Integration.Ord.AxisField.Lower
