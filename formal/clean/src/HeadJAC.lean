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




noncomputable def mainJ : Term55 := (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.add (.mul (.mul (.pow (.atom 0) 2) (.sub (.atom 42) (.mul hubT (.atom 41)))) (.sub (.mul (.lit 3) (.sub (.atom 42) (.mul hubT (.atom 41)))) (.atom 41))) (.mul (.atom 52) (.add (.add (.mul (.add (.sub (.add (.add (.sub (.sub (.mul (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.atom 3)) hubT) (.mul (.mul (.lit 6) (.atom 2)) (.atom 3))) (.mul (.lit 12) (.atom 43))) (.mul (.mul (.lit 14) hubT) (.pow (.atom 41) 2))) (.mul (.lit 7) (.pow (.atom 41) 2))) (.mul (.mul (.lit 38) (.atom 41)) (.atom 42))) (.mul (.lit 4) (.pow (.atom 42) 2))) (.atom 52)) (.mul (.add (.add (.mul (.mul (.neg (.lit 24)) hubT) (.atom 41)) (.mul (.lit 5) (.atom 41))) (.mul (.lit 10) (.atom 42))) (.atom 53))) (.atom 54)))))

theorem readmainJ (h : Ready u m) (r : Remaining) :
    readW0q h r mainJ = ((48*((realInclusion m.a)^2))*(((((k h)^2)*((X h)-((hub m r)*(W h))))*((3*((X h)-((hub m r)*(W h))))-(W h)))+((torque h)*(((((((((((((-4)*(realInclusion m.a))*(realInclusion m.b))*(hub m r))-((6*(realInclusion m.a))*(realInclusion m.b)))-(12*(δ (X h))))+((14*(hub m r))*((W h)^2)))+(7*((W h)^2)))-((38*(W h))*(X h)))+(4*((X h)^2)))*(torque h))+((((((-24)*(hub m r))*(W h))+(5*(W h)))+(10*(X h)))*(δ (torque h))))+(δ (δ (torque h))))))) := by
  have z : readW0q h r mainJ = ((((48:ℕ):K)*((realInclusion m.a)^2))*(((((k h)^2)*((X h)-((hub m r)*(W h))))*((((3:ℕ):K)*((X h)-((hub m r)*(W h))))-(W h)))+((torque h)*(((((((((((((-((4:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*(hub m r))-((((6:ℕ):K)*(realInclusion m.a))*(realInclusion m.b)))-(((12:ℕ):K)*(δ (X h))))+((((14:ℕ):K)*(hub m r))*((W h)^2)))+(((7:ℕ):K)*((W h)^2)))-((((38:ℕ):K)*(W h))*(X h)))+(((4:ℕ):K)*((X h)^2)))*(torque h))+((((((-((24:ℕ):K))*(hub m r))*(W h))+(((5:ℕ):K)*(W h)))+(((10:ℕ):K)*(X h)))*(δ (torque h))))+(δ (δ (torque h))))))) := rfl
  simpa only [Nat.cast_ofNat] using z
noncomputable def multJ0 : Term55 := (.mul (.lit 3) (.add (.add (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.neg (.lit 6)) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.pow (.atom 0) 2)) (.atom 4)) (.mul (.mul (.mul (.mul (.lit 12) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 6))) (.mul (.mul (.mul (.lit 28) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.lit 32) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 52) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 9) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 36) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 48) (.atom 2)) (.atom 53)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 42) (.atom 2)) (.pow (.atom 0) 2)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 116) (.atom 2)) (.pow (.atom 0) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 28) (.atom 2)) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 3)) (.pow (.atom 0) 2)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 15) (.pow (.atom 0) 2)) (.atom 7)) (.pow (.atom 41) 3))))
noncomputable def multJ1 : Term55 := (.mul (.mul (.neg (.lit 9)) (.atom 2)) (.add (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.sub (.mul (.mul (.mul (.mul (.mul (.lit 15) (.atom 2)) (.pow (.atom 3) 2)) (.pow (.atom 0) 2)) (.atom 4)) (.atom 41)) (.mul (.mul (.mul (.mul (.lit 6) (.atom 2)) (.pow (.atom 3) 2)) (.pow (.atom 0) 2)) (.atom 7))) (.mul (.mul (.mul (.mul (.lit 48) (.atom 2)) (.atom 3)) (.atom 53)) (.atom 52))) (.mul (.mul (.mul (.mul (.mul (.lit 30) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 6)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 100) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 44) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 4) (.atom 3)) (.pow (.atom 0) 2)) (.atom 4)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 3)) (.pow (.atom 0) 2)) (.atom 7)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 2)) (.atom 6)) (.pow (.atom 41) 3))) (.mul (.mul (.lit 32) (.pow (.atom 0) 2)) (.pow (.atom 41) 3))))
noncomputable def multJ2 : Term55 := (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 2)) (.atom 41)) (.add (.mul (.mul (.neg (.lit 3)) (.atom 2)) (.atom 3)) (.pow (.atom 41) 2)))
noncomputable def multJ3 : Term55 := (.mul (.mul (.mul (.neg (.lit 72)) (.atom 2)) (.pow (.atom 0) 2)) (.add (.mul (.neg (.atom 2)) (.atom 3)) (.pow (.atom 41) 2)))
noncomputable def multJ4 : Term55 := (.mul (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.pow (.atom 0) 2)) (.add (.mul (.neg (.atom 2)) (.atom 3)) (.mul (.lit 3) (.pow (.atom 41) 2))))

noncomputable def rowJ : PackT.Data := (((((SmallAB.sweep.plus ((runCode multJ0).mul (runCode tag0)).neg).plus ((runCode multJ1).mul (runCode tag1)).neg).plus ((runCode multJ2).mul (runCode tag2)).neg).plus ((runCode multJ3).mul (runCode tag3)).neg).plus ((runCode multJ4).mul (runCode tag4)).neg)

theorem certJ : test 0 0 2 ((runCode mainJ).plus rowJ.neg)=true := by decide +kernel

theorem reducedJ (r : Remaining) (rows : FieldRows h r) (u : Tags m r)
    {s t : K} (g : Box O s t 0 (symbolW0q h r)) :
    Reduces O (t^2*readW0q h r mainJ) 0 := by
  have u0 : PackT.Correct (symbolW0q h r) 0 rowJ := by
    have p := ((((((SmallAB.sweep_correct r rows).plus (((runCode_spec h r multJ0).mul (u.zero0 h)).neg)).plus (((runCode_spec h r multJ1).mul (u.zero1 h)).neg)).plus (((runCode_spec h r multJ2).mul (u.zero2 h)).neg)).plus (((runCode_spec h r multJ3).mul (u.zero3 h)).neg)).plus (((runCode_spec h r multJ4).mul (u.zero4 h)).neg))
    simp only [mul_zero,neg_zero,add_zero] at p
    exact p
  simpa only [pow_zero,one_mul] using transfer r g u0 0 2 mainJ certJ

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
