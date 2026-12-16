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

noncomputable def rhsR : Term55 := (.sub (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.sub (.add (.sub (.sub (.mul (.mul (.atom 2) (.pow (.atom 3) 2)) (.atom 4)) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 3) 2)) (.atom 52))) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 3) 2)) (.pow (.atom 4) 2)) (.pow (.atom 52) 2))) (.mul (.mul (.mul (.lit 28) (.pow (.atom 3) 2)) (.atom 4)) (.pow (.atom 52) 3))) (.mul (.mul (.lit 24) (.pow (.atom 3) 2)) (.pow (.atom 52) 4))) (.mul (.mul (.lit 3) (.atom 3)) (.pow (.atom 4) 3))) (.mul (.mul (.mul (.lit 10) (.atom 3)) (.pow (.atom 4) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 67) (.atom 3)) (.atom 4)) (.pow (.atom 52) 2))) (.mul (.mul (.lit 70) (.atom 3)) (.pow (.atom 52) 3))) (.mul (.lit 10) (.pow (.atom 4) 2))) (.mul (.mul (.lit 32) (.atom 4)) (.atom 52))) (.mul (.lit 24) (.pow (.atom 52) 2)))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 3)) (.pow (.atom 41) 2)) (.add (.sub (.add (.mul (.mul (.neg (.lit 3)) (.atom 2)) (.atom 4)) (.mul (.mul (.lit 6) (.atom 2)) (.atom 52))) (.mul (.mul (.lit 9) (.atom 4)) (.pow (.atom 52) 3))) (.mul (.lit 17) (.pow (.atom 52) 4)))))

theorem readrhsR (h : Ready u m) (r : Remaining) :
    readW0q h r rhsR = (((4*((realInclusion m.a)^2))*(((((((((((((((realInclusion m.a)*((realInclusion m.b)^2))*(realInclusion m.lam))-(((2*(realInclusion m.a))*((realInclusion m.b)^2))*(torque h)))-((realInclusion m.a)*(realInclusion m.b)))+(((8*((realInclusion m.b)^2))*((realInclusion m.lam)^2))*((torque h)^2)))-(((28*((realInclusion m.b)^2))*(realInclusion m.lam))*((torque h)^3)))+((24*((realInclusion m.b)^2))*((torque h)^4)))-((3*(realInclusion m.b))*((realInclusion m.lam)^3)))-(((10*(realInclusion m.b))*((realInclusion m.lam)^2))*(torque h)))+(((67*(realInclusion m.b))*(realInclusion m.lam))*((torque h)^2)))-((70*(realInclusion m.b))*((torque h)^3)))+(10*((realInclusion m.lam)^2)))-((32*(realInclusion m.lam))*(torque h)))+(24*((torque h)^2))))-((((8*(realInclusion m.a))*(realInclusion m.b))*((W h)^2))*((((((-3)*(realInclusion m.a))*(realInclusion m.lam))+((6*(realInclusion m.a))*(torque h)))-((9*(realInclusion m.lam))*((torque h)^3)))+(17*((torque h)^4))))) := by
  have z : readW0q h r rhsR = (((((4:ℕ):K)*((realInclusion m.a)^2))*(((((((((((((((realInclusion m.a)*((realInclusion m.b)^2))*(realInclusion m.lam))-(((((2:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(torque h)))-((realInclusion m.a)*(realInclusion m.b)))+(((((8:ℕ):K)*((realInclusion m.b)^2))*((realInclusion m.lam)^2))*((torque h)^2)))-(((((28:ℕ):K)*((realInclusion m.b)^2))*(realInclusion m.lam))*((torque h)^3)))+((((24:ℕ):K)*((realInclusion m.b)^2))*((torque h)^4)))-((((3:ℕ):K)*(realInclusion m.b))*((realInclusion m.lam)^3)))-(((((10:ℕ):K)*(realInclusion m.b))*((realInclusion m.lam)^2))*(torque h)))+(((((67:ℕ):K)*(realInclusion m.b))*(realInclusion m.lam))*((torque h)^2)))-((((70:ℕ):K)*(realInclusion m.b))*((torque h)^3)))+(((10:ℕ):K)*((realInclusion m.lam)^2)))-((((32:ℕ):K)*(realInclusion m.lam))*(torque h)))+(((24:ℕ):K)*((torque h)^2))))-((((((8:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((W h)^2))*((((((-((3:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))+((((6:ℕ):K)*(realInclusion m.a))*(torque h)))-((((9:ℕ):K)*(realInclusion m.lam))*((torque h)^3)))+(((17:ℕ):K)*((torque h)^4))))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polyrhsR {E : Type} [_root_.Field E] (a b l t w : E) := 4*a^2*(a*b^2*l - 2*a*b^2*t - a*b + 8*b^2*l^2*t^2 - 28*b^2*l*t^3 + 24*b^2*t^4 - 3*b*l^3 - 10*b*l^2*t + 67*b*l*t^2 - 70*b*t^3 + 10*l^2 - 32*l*t + 24*t^2) - 8*a*b*w^2*(-3*a*l + 6*a*t - 9*l*t^3 + 17*t^4)

theorem liftrhsR (r : Remaining) (co : ConstantsIn O) {w t : ResidueField O}
    (rt : Reduces O (torque h) t) (rw : Reduces O (W h) w) : Reduces O (readW0q h r rhsR)
      (polyrhsR (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) t w) := by
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  rw [readrhsR]
  have z := ((((num O 4).mul (ra.pow 2)).mul ((((((((((((((ra.mul (rb.pow 2)).mul rl).sub ((((num O 2).mul ra).mul (rb.pow 2)).mul rt)).sub (ra.mul rb)).add ((((num O 8).mul (rb.pow 2)).mul (rl.pow 2)).mul (rt.pow 2))).sub ((((num O 28).mul (rb.pow 2)).mul rl).mul (rt.pow 3))).add (((num O 24).mul (rb.pow 2)).mul (rt.pow 4))).sub (((num O 3).mul rb).mul (rl.pow 3))).sub ((((num O 10).mul rb).mul (rl.pow 2)).mul rt)).add ((((num O 67).mul rb).mul rl).mul (rt.pow 2))).sub (((num O 70).mul rb).mul (rt.pow 3))).add ((num O 10).mul (rl.pow 2))).sub (((num O 32).mul rl).mul rt)).add ((num O 24).mul (rt.pow 2)))).sub (((((num O 8).mul ra).mul rb).mul (rw.pow 2)).mul (((((((num O 3).neg).mul ra).mul rl).add (((num O 6).mul ra).mul rt)).sub (((num O 9).mul rl).mul (rt.pow 3))).add ((num O 17).mul (rt.pow 4)))))
  simp only [Nat.cast_ofNat] at z
  exact z

noncomputable def epR : Term55 := .add (.mul (.pow (.atom 0) 2) topR1) rhsR

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
