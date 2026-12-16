import RowsZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ



noncomputable def upR : Term55 := (.add (.add (.add (.mul (.add (.sub (.mul (.mul (.lit 4) (.atom 41)) (.atom 42)) (.mul (.lit 4) (.pow (.atom 41) 2))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 3))) (.pow (.atom 52) 2)) (.mul (.mul (.lit 8) (.atom 52)) (.atom 54))) (.mul (.mul (.sub (.mul (.lit 20) (.atom 41)) (.mul (.lit 16) (.atom 42))) (.atom 52)) (.atom 53))) (.mul (.lit 8) (.pow (.atom 53) 2)))

theorem upRRead (h : Ready u m) (r : Remaining) :
    readW0q h r upR = ((((((((4*(W h))*(X h))-(4*((W h)^2)))+((2*(realInclusion m.a))*(realInclusion m.b)))*((torque h)^2))+((8*(torque h))*(δ (δ (torque h)))))+((((20*(W h))-(16*(X h)))*(torque h))*(δ (torque h))))+(8*((δ (torque h))^2))) := by
  have z : readW0q h r upR = ((((((((((4:ℕ):K)*(W h))*(X h))-(((4:ℕ):K)*((W h)^2)))+((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b)))*((torque h)^2))+((((8:ℕ):K)*(torque h))*(δ (δ (torque h)))))+((((((20:ℕ):K)*(W h))-(((16:ℕ):K)*(X h)))*(torque h))*(δ (torque h))))+(((8:ℕ):K)*((δ (torque h))^2))) := rfl
  simpa only [Nat.cast_ofNat] using z

theorem upRTest : test 2 4 2 ((runCode upR).plus baseR.neg)=true := by decide +kernel

theorem upRFace (r : Remaining) (rows : FieldRows h r) {s t : K}
    (g : Box O s t 2 (symbolW0q h r)) :
    Reduces O (s^4*t^2*readW0q h r upR) 0 :=
  transfer r g (correctR r rows) 4 2 upR upRTest

noncomputable def upH : Term55 := (.mul (.sub (.mul (.mul (.lit 26) (.atom 41)) (.atom 53)) (.mul (.add (.mul (.lit 10) (.pow (.atom 41) 2)) (.mul (.mul (.lit 2) (.atom 2)) (.atom 3))) (.atom 52))) (.pow (.atom 52) 2))

theorem upHRead (h : Ready u m) (r : Remaining) :
    readW0q h r upH = ((((26*(W h))*(δ (torque h)))-(((10*((W h)^2))+((2*(realInclusion m.a))*(realInclusion m.b)))*(torque h)))*((torque h)^2)) := by
  have z : readW0q h r upH = ((((((26:ℕ):K)*(W h))*(δ (torque h)))-(((((10:ℕ):K)*((W h)^2))+((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b)))*(torque h)))*((torque h)^2)) := rfl
  simpa only [Nat.cast_ofNat] using z

theorem upHTest : test 2 6 3 ((runCode upH).plus (shiftedH 2).neg)=true := by decide +kernel

theorem upHFace (r : Remaining) (rows : FieldRows h r) {s t : K}
    (g : Box O s t 2 (symbolW0q h r)) :
    Reduces O (s^6*t^3*readW0q h r upH) 0 :=
  transfer r g (correctShift r rows 2) 6 3 upH upHTest

noncomputable def downR : Term55 := (.mul (.pow (.atom 0) 2) (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 41)) (.atom 42)) (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 41) 2))) (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 3))) (.mul (.mul (.lit 4) (.atom 2)) (.atom 43))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 3) 2)) (.atom 8))) (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.atom 3)) (.atom 6))) (.mul (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 3)) (.atom 7)) (.atom 41))) (.mul (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2)) (.atom 4))) (.mul (.mul (.mul (.atom 2) (.atom 3)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 2) (.atom 3)) (.atom 8)) (.pow (.atom 41) 2))))

theorem downRRead (h : Ready u m) (r : Remaining) :
    readW0q h r downR = (((k h)^2)*(((((((((((((12*(realInclusion m.a))*(W h))*(X h))-((4*(realInclusion m.a))*((W h)^2)))-((4*((realInclusion m.a)^2))*(realInclusion m.b)))+((4*(realInclusion m.a))*(δ (X h))))-(((4*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 2))))+(((2*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 0))))-((((6*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 1)))*(W h)))+((((realInclusion m.a)^2)*((realInclusion m.b)^2))*(realInclusion m.lam)))+((((realInclusion m.a)*(realInclusion m.b))*(realInclusion m.lam))*((W h)^2)))-(((4*(realInclusion m.a))*(realInclusion (r.p₂ 0)))*((W h)^2)))+(((2*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((W h)^2)))) := by
  have z : readW0q h r downR = (((k h)^2)*(((((((((((((((12:ℕ):K)*(realInclusion m.a))*(W h))*(X h))-((((4:ℕ):K)*(realInclusion m.a))*((W h)^2)))-((((4:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b)))+((((4:ℕ):K)*(realInclusion m.a))*(δ (X h))))-(((((4:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 2))))+(((((2:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 0))))-((((((6:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 1)))*(W h)))+((((realInclusion m.a)^2)*((realInclusion m.b)^2))*(realInclusion m.lam)))+((((realInclusion m.a)*(realInclusion m.b))*(realInclusion m.lam))*((W h)^2)))-(((((4:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 0)))*((W h)^2)))+(((((2:ℕ):K)*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((W h)^2)))) := rfl
  simpa only [Nat.cast_ofNat] using z

theorem downRTest : test 0 2 2 ((runCode downR).plus lowerR.neg)=true := by decide +kernel

theorem downRFace (r : Remaining) (rows : FieldRows h r) {s t : K}
    (g : Box O s t 0 (symbolW0q h r)) :
    Reduces O (s^2*t^2*readW0q h r downR) 0 :=
  transfer r g (correctLower r rows) 2 2 downR downRTest

noncomputable def downH : Term55 := (.mul (.pow (.atom 0) 2) (.sub (.add (.mul (.add (.add (.add (.sub (.mul (.lit 6) (.pow (.atom 41) 2)) (.mul (.mul (.lit 12) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 3))) (.mul (.lit 2) (.atom 43))) (.mul (.lit 8) (.pow (.atom 42) 2))) (.atom 52)) (.mul (.sub (.mul (.lit 2) (.atom 42)) (.atom 41)) (.atom 53))) (.atom 54)))

theorem downHRead (h : Ready u m) (r : Remaining) :
    readW0q h r downH = (((k h)^2)*((((((((6*((W h)^2))-((12*(W h))*(X h)))+((2*(realInclusion m.a))*(realInclusion m.b)))+(2*(δ (X h))))+(8*((X h)^2)))*(torque h))+(((2*(X h))-(W h))*(δ (torque h))))-(δ (δ (torque h))))) := by
  have z : readW0q h r downH = (((k h)^2)*((((((((((6:ℕ):K)*((W h)^2))-((((12:ℕ):K)*(W h))*(X h)))+((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b)))+(((2:ℕ):K)*(δ (X h))))+(((8:ℕ):K)*((X h)^2)))*(torque h))+(((((2:ℕ):K)*(X h))-(W h))*(δ (torque h))))-(δ (δ (torque h))))) := rfl
  simpa only [Nat.cast_ofNat] using z

theorem downHTest : test 0 2 3 ((runCode downH).plus (shiftedH 3).neg)=true := by decide +kernel

theorem downHFace (r : Remaining) (rows : FieldRows h r) {s t : K}
    (g : Box O s t 0 (symbolW0q h r)) :
    Reduces O (s^2*t^3*readW0q h r downH) 0 :=
  transfer r g (correctShift r rows 3) 2 3 downH downHTest

end FaceZ
end QSR.Integration.Ord.AxisField.Lower
