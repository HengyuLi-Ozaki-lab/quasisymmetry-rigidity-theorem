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

noncomputable def var0 : Term55 := (.mul (.neg (.pow (.atom 52) 2)) (.atom 41))

theorem readvar0 (h : Ready u m) (r : Remaining) :
    readW0q h r var0 = ((-((torque h)^2))*(W h)) := by
  have z : readW0q h r var0 = ((-((torque h)^2))*(W h)) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polyvar0 {E : Type} [_root_.Field E] (t w : E) := -t^2*w

theorem liftvar0 (r : Remaining)  {w t : ResidueField O}
    (rt : Reduces O (torque h) t) (rw : Reduces O (W h) w) : Reduces O (readW0q h r var0)
      (polyvar0 t w) := by
  rw [readvar0]
  have z := (((rt.pow 2).neg).mul rw)

  exact z
noncomputable def xp0 : Term55 := .sub (.mul (.pow (.atom 0) 2) tag6) var0

noncomputable def var1 : Term55 := (.add (.sub (.add (.mul (.mul (.atom 2) (.atom 3)) (.pow (.atom 52) 2)) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 52))) (.mul (.mul (.lit 3) (.pow (.atom 52) 2)) (.pow (.atom 41) 2)))

theorem readvar1 (h : Ready u m) (r : Remaining) :
    readW0q h r var1 = ((((((realInclusion m.a)*(realInclusion m.b))*((torque h)^2))+((realInclusion m.a)*(realInclusion m.lam)))-((2*(realInclusion m.a))*(torque h)))+((3*((torque h)^2))*((W h)^2))) := by
  have z : readW0q h r var1 = ((((((realInclusion m.a)*(realInclusion m.b))*((torque h)^2))+((realInclusion m.a)*(realInclusion m.lam)))-((((2:ℕ):K)*(realInclusion m.a))*(torque h)))+((((3:ℕ):K)*((torque h)^2))*((W h)^2))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polyvar1 {E : Type} [_root_.Field E] (a b l t w : E) := a*b*t^2 + a*l - 2*a*t + 3*t^2*w^2

theorem liftvar1 (r : Remaining) (co : ConstantsIn O) {w t : ResidueField O}
    (rt : Reduces O (torque h) t) (rw : Reduces O (W h) w) : Reduces O (readW0q h r var1)
      (polyvar1 (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) t w) := by
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  rw [readvar1]
  have z := (((((ra.mul rb).mul (rt.pow 2)).add (ra.mul rl)).sub (((num O 2).mul ra).mul rt)).add (((num O 3).mul (rt.pow 2)).mul (rw.pow 2)))
  simp only [Nat.cast_ofNat] at z
  exact z
noncomputable def xp1 : Term55 := .sub (.mul (.pow (.atom 0) 2) tag7) var1

noncomputable def var2 : Term55 := (.sub (.add (.sub (.mul (.mul (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2)) (.atom 41)) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 4)) (.atom 41))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 52)) (.atom 41))) (.mul (.mul (.lit 12) (.pow (.atom 52) 2)) (.pow (.atom 41) 3)))

theorem readvar2 (h : Ready u m) (r : Remaining) :
    readW0q h r var2 = ((((((((-8)*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2))*(W h))-(((4*(realInclusion m.a))*(realInclusion m.lam))*(W h)))+(((8*(realInclusion m.a))*(torque h))*(W h)))-((12*((torque h)^2))*((W h)^3))) := by
  have z : readW0q h r var2 = ((((((((-((8:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2))*(W h))-(((((4:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*(W h)))+(((((8:ℕ):K)*(realInclusion m.a))*(torque h))*(W h)))-((((12:ℕ):K)*((torque h)^2))*((W h)^3))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polyvar2 {E : Type} [_root_.Field E] (a b l t w : E) := -8*a*b*t^2*w - 4*a*l*w + 8*a*t*w - 12*t^2*w^3

theorem liftvar2 (r : Remaining) (co : ConstantsIn O) {w t : ResidueField O}
    (rt : Reduces O (torque h) t) (rw : Reduces O (W h) w) : Reduces O (readW0q h r var2)
      (polyvar2 (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) t w) := by
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  rw [readvar2]
  have z := (((((((((num O 8).neg).mul ra).mul rb).mul (rt.pow 2)).mul rw).sub ((((num O 4).mul ra).mul rl).mul rw)).add ((((num O 8).mul ra).mul rt).mul rw)).sub (((num O 12).mul (rt.pow 2)).mul (rw.pow 3)))
  simp only [Nat.cast_ofNat] at z
  exact z
noncomputable def xp2 : Term55 := .sub (.mul (.pow (.atom 0) 2) tag8) var2

noncomputable def var3 : Term55 := (.add (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.pow (.atom 52) 2)) (.mul (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4))) (.mul (.mul (.mul (.lit 12) (.pow (.atom 2) 2)) (.atom 3)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 60) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 18) (.atom 2)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 36) (.atom 2)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.lit 60) (.pow (.atom 52) 2)) (.pow (.atom 41) 4)))

theorem readvar3 (h : Ready u m) (r : Remaining) :
    readW0q h r var3 = (((((((((8*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((torque h)^2))+(((6*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam)))-(((12*((realInclusion m.a)^2))*(realInclusion m.b))*(torque h)))+((((60*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2))*((W h)^2)))+(((18*(realInclusion m.a))*(realInclusion m.lam))*((W h)^2)))-(((36*(realInclusion m.a))*(torque h))*((W h)^2)))+((60*((torque h)^2))*((W h)^4))) := by
  have z : readW0q h r var3 = (((((((((((8:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((torque h)^2))+(((((6:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam)))-(((((12:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(torque h)))+((((((60:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2))*((W h)^2)))+(((((18:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*((W h)^2)))-(((((36:ℕ):K)*(realInclusion m.a))*(torque h))*((W h)^2)))+((((60:ℕ):K)*((torque h)^2))*((W h)^4))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polyvar3 {E : Type} [_root_.Field E] (a b l t w : E) := 8*a^2*b^2*t^2 + 6*a^2*b*l - 12*a^2*b*t + 60*a*b*t^2*w^2 + 18*a*l*w^2 - 36*a*t*w^2 + 60*t^2*w^4

theorem liftvar3 (r : Remaining) (co : ConstantsIn O) {w t : ResidueField O}
    (rt : Reduces O (torque h) t) (rw : Reduces O (W h) w) : Reduces O (readW0q h r var3)
      (polyvar3 (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) t w) := by
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  rw [readvar3]
  have z := ((((((((((num O 8).mul (ra.pow 2)).mul (rb.pow 2)).mul (rt.pow 2)).add ((((num O 6).mul (ra.pow 2)).mul rb).mul rl)).sub ((((num O 12).mul (ra.pow 2)).mul rb).mul rt)).add (((((num O 60).mul ra).mul rb).mul (rt.pow 2)).mul (rw.pow 2))).add ((((num O 18).mul ra).mul rl).mul (rw.pow 2))).sub ((((num O 36).mul ra).mul rt).mul (rw.pow 2))).add (((num O 60).mul (rt.pow 2)).mul (rw.pow 4)))
  simp only [Nat.cast_ofNat] at z
  exact z
noncomputable def xp3 : Term55 := .sub (.mul (.pow (.atom 0) 2) tag9) var3

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
