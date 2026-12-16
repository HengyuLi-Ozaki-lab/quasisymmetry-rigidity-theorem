import LabelsAC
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
namespace SmallAC
open FaceZ




noncomputable def mainR : Term55 := (.mul (.mul (.lit 4) (.atom 2)) (.add (.add (.add (.add (.mul (.pow (.atom 0) 2) (.add (.add (.atom 43) (.mul (.mul (.lit 3) (.atom 41)) (.atom 42))) (.mul hubT (.sub (.mul (.atom 2) (.atom 3)) (.mul (.lit 2) (.pow (.atom 41) 2)))))) (.mul (.add (.sub (.mul (.atom 2) (.atom 3)) (.mul (.lit 2) (.pow (.atom 41) 2))) (.mul (.mul (.lit 2) (.atom 41)) (.atom 42))) (.pow (.atom 52) 2))) (.mul (.mul (.sub (.mul (.lit 10) (.atom 41)) (.mul (.lit 8) (.atom 42))) (.atom 53)) (.atom 52))) (.mul (.mul (.lit 4) (.atom 54)) (.atom 52))) (.mul (.lit 4) (.pow (.atom 53) 2))))

theorem readmainR (h : Ready u m) (r : Remaining) :
    readW0q h r mainR = ((4*(realInclusion m.a))*(((((((k h)^2)*(((δ (X h))+((3*(W h))*(X h)))+((hub m r)*(((realInclusion m.a)*(realInclusion m.b))-(2*((W h)^2))))))+(((((realInclusion m.a)*(realInclusion m.b))-(2*((W h)^2)))+((2*(W h))*(X h)))*((torque h)^2)))+((((10*(W h))-(8*(X h)))*(δ (torque h)))*(torque h)))+((4*(δ (δ (torque h))))*(torque h)))+(4*((δ (torque h))^2)))) := by
  have z : readW0q h r mainR = ((((4:ℕ):K)*(realInclusion m.a))*(((((((k h)^2)*(((δ (X h))+((((3:ℕ):K)*(W h))*(X h)))+((hub m r)*(((realInclusion m.a)*(realInclusion m.b))-(((2:ℕ):K)*((W h)^2))))))+(((((realInclusion m.a)*(realInclusion m.b))-(((2:ℕ):K)*((W h)^2)))+((((2:ℕ):K)*(W h))*(X h)))*((torque h)^2)))+((((((10:ℕ):K)*(W h))-(((8:ℕ):K)*(X h)))*(δ (torque h)))*(torque h)))+((((4:ℕ):K)*(δ (δ (torque h))))*(torque h)))+(((4:ℕ):K)*((δ (torque h))^2)))) := rfl
  simpa only [Nat.cast_ofNat] using z
noncomputable def multR0 : Term55 := (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.neg (.lit 2)) (.atom 2)) (.atom 3)) (.pow (.atom 41) 2)))
noncomputable def multR1 : Term55 := (.mul (.mul (.mul (.mul (.neg (.lit 6)) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 41))

noncomputable def rowR : PackT.Data := ((lowerR.plus ((runCode multR0).mul (runCode tag0)).neg).plus ((runCode multR1).mul (runCode tag1)).neg)

theorem certR : test 0 0 2 ((runCode mainR).plus rowR.neg)=true := by decide +kernel

theorem reducedR (r : Remaining) (rows : FieldRows h r) (u : Tags m r)
    {s t : K} (g : Box O s t 0 (symbolW0q h r)) :
    Reduces O (t^2*readW0q h r mainR) 0 := by
  have u0 : PackT.Correct (symbolW0q h r) 0 rowR := by
    have p := (((correctLower r rows).plus (((runCode_spec h r multR0).mul (u.zero0 h)).neg)).plus (((runCode_spec h r multR1).mul (u.zero1 h)).neg))
    simp only [mul_zero,neg_zero,add_zero] at p
    exact p
  simpa only [pow_zero,one_mul] using transfer r g u0 0 2 mainR certR

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
