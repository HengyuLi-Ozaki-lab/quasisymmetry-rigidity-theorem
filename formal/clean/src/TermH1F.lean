import Flat1F
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

noncomputable def rhsH : Term55 := (.sub (.mul (.atom 2) (.add (.sub (.sub (.add (.add (.add (.sub (.mul (.mul (.neg (.lit 6)) (.atom 2)) (.pow (.atom 3) 2)) (.mul (.mul (.mul (.lit 8) (.pow (.atom 3) 2)) (.atom 4)) (.pow (.atom 52) 2))) (.mul (.mul (.lit 12) (.pow (.atom 3) 2)) (.pow (.atom 52) 3))) (.mul (.mul (.lit 3) (.atom 3)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.lit 14) (.atom 3)) (.atom 4)) (.atom 52))) (.mul (.mul (.lit 32) (.atom 3)) (.pow (.atom 52) 2))) (.mul (.lit 10) (.atom 4))) (.mul (.lit 12) (.atom 52)))) (.mul (.mul (.mul (.lit 16) (.atom 3)) (.pow (.atom 41) 2)) (.add (.atom 2) (.pow (.atom 52) 3))))

theorem readrhsH (h : Ready u m) (r : Remaining) :
    readW0q h r rhsH = (((realInclusion m.a)*((((((((((-6)*(realInclusion m.a))*((realInclusion m.b)^2))-(((8*((realInclusion m.b)^2))*(realInclusion m.lam))*((torque h)^2)))+((12*((realInclusion m.b)^2))*((torque h)^3)))+((3*(realInclusion m.b))*((realInclusion m.lam)^2)))+(((14*(realInclusion m.b))*(realInclusion m.lam))*(torque h)))-((32*(realInclusion m.b))*((torque h)^2)))-(10*(realInclusion m.lam)))+(12*(torque h))))-(((16*(realInclusion m.b))*((W h)^2))*((realInclusion m.a)+((torque h)^3)))) := by
  have z : readW0q h r rhsH = (((realInclusion m.a)*((((((((((-((6:ℕ):K))*(realInclusion m.a))*((realInclusion m.b)^2))-(((((8:ℕ):K)*((realInclusion m.b)^2))*(realInclusion m.lam))*((torque h)^2)))+((((12:ℕ):K)*((realInclusion m.b)^2))*((torque h)^3)))+((((3:ℕ):K)*(realInclusion m.b))*((realInclusion m.lam)^2)))+(((((14:ℕ):K)*(realInclusion m.b))*(realInclusion m.lam))*(torque h)))-((((32:ℕ):K)*(realInclusion m.b))*((torque h)^2)))-(((10:ℕ):K)*(realInclusion m.lam)))+(((12:ℕ):K)*(torque h))))-(((((16:ℕ):K)*(realInclusion m.b))*((W h)^2))*((realInclusion m.a)+((torque h)^3)))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polyrhsH {E : Type} [_root_.Field E] (a b l t w : E) := a*(-6*a*b^2 - 8*b^2*l*t^2 + 12*b^2*t^3 + 3*b*l^2 + 14*b*l*t - 32*b*t^2 - 10*l + 12*t) - 16*b*w^2*(a + t^3)

theorem liftrhsH (r : Remaining) (co : ConstantsIn O) {w t : ResidueField O}
    (rt : Reduces O (torque h) t) (rw : Reduces O (W h) w) : Reduces O (readW0q h r rhsH)
      (polyrhsH (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) t w) := by
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  rw [readrhsH]
  have z := ((ra.mul (((((((((((num O 6).neg).mul ra).mul (rb.pow 2)).sub ((((num O 8).mul (rb.pow 2)).mul rl).mul (rt.pow 2))).add (((num O 12).mul (rb.pow 2)).mul (rt.pow 3))).add (((num O 3).mul rb).mul (rl.pow 2))).add ((((num O 14).mul rb).mul rl).mul rt)).sub (((num O 32).mul rb).mul (rt.pow 2))).sub ((num O 10).mul rl)).add ((num O 12).mul rt))).sub ((((num O 16).mul rb).mul (rw.pow 2)).mul (ra.add (rt.pow 3))))
  simp only [Nat.cast_ofNat] at z
  exact z

noncomputable def hp : Term55 := .sub (.mul (.mul (.mul (.lit 2) (.atom 3)) (.pow (.atom 0) 2)) (.sub (.atom 54) (.mul (.atom 41) (.atom 53)))) rhsH

theorem readhp (h : Ready u m) (r : Remaining) :
    readW0q h r hp = 2*realInclusion m.b*k h^2*(δ (δ (torque h))-W h*δ (torque h))-readW0q h r rhsH := by
  have t : readW0q h r hp = (((2:ℕ):K)*realInclusion m.b*k h^2*
    (δ (δ (torque h))-W h*δ (torque h)))-readW0q h r rhsH := rfl
  simpa only [Nat.cast_ofNat] using t

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
