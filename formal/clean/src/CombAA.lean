import UpAA
import Cells15V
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
namespace LiftAA
open FaceZ



noncomputable def comb0 : Term55 := (.mul (.lit 12) (.pow (.atom 2) 2))
noncomputable def comb1 : Term55 := (.mul (.mul (.neg (.lit 2)) (.pow (.atom 0) 2)) (.atom 41))
noncomputable def comb2 : Term55 := (.add (.mul (.mul (.neg (.lit 4)) (.pow (.atom 0) 2)) (.add (.mul (.atom 2) (.atom 3)) (.mul (.mul (.lit 2) (.atom 41)) (.atom 41)))) (.mul (.mul (.lit 28) (.atom 52)) (.atom 2)))
noncomputable def comb3 : Term55 := (.add (.mul (.mul (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.atom 3)) (.atom 41)) (.atom 2)) (.mul (.mul (.lit 4) (.atom 2)) (.add (.sub (.mul (.mul (.lit 25) (.atom 41)) (.atom 52)) (.mul (.mul (.lit 12) (.atom 42)) (.atom 52))) (.mul (.lit 12) (.atom 53)))))
noncomputable def comb4 : Term55 := (.add (.mul (.mul (.mul (.mul (.neg (.lit 10)) (.pow (.atom 0) 2)) (.atom 3)) (.add (.mul (.atom 2) (.atom 3)) (.mul (.atom 41) (.atom 41)))) (.atom 2)) (.mul (.atom 2) (.sub (.sub (.add (.add (.add (.sub (.mul (.lit 24) (.atom 54)) (.mul (.mul (.mul (.lit 63) (.atom 41)) (.atom 41)) (.atom 52))) (.mul (.mul (.mul (.lit 24) (.atom 41)) (.atom 42)) (.atom 52))) (.mul (.mul (.mul (.lit 40) (.atom 2)) (.atom 3)) (.atom 52))) (.mul (.mul (.lit 84) (.atom 41)) (.atom 53))) (.mul (.mul (.lit 48) (.atom 42)) (.atom 53))) (.div (.mul (.mul (.lit 180) (.atom 2)) (.pow (.atom 52) 2)) (.pow (.atom 0) 2)))))
noncomputable def combTop : Term55 := (.add (.add (.add (.add (.add (.mul (.mul (.mul (.neg (.lit 828)) (.pow (.atom 41) 3)) (.pow (.atom 52) 2)) (.atom 53)) (.mul (.mul (.mul (.lit 312) (.pow (.atom 41) 2)) (.atom 52)) (.pow (.atom 53) 2))) (.mul (.mul (.lit 156) (.pow (.atom 41) 4)) (.pow (.atom 52) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 48) (.atom 2)) (.atom 3)) (.atom 41)) (.atom 42)) (.pow (.atom 52) 3))) (.add (.add (.sub (.mul (.mul (.mul (.mul (.lit 234) (.atom 2)) (.atom 3)) (.pow (.atom 41) 2)) (.pow (.atom 52) 3)) (.mul (.mul (.mul (.mul (.mul (.lit 696) (.atom 2)) (.atom 3)) (.atom 41)) (.pow (.atom 52) 2)) (.atom 53))) (.mul (.mul (.mul (.lit 84) (.pow (.atom 41) 3)) (.atom 42)) (.pow (.atom 52) 3))) (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.pow (.atom 52) 3)))) (.mul (.div (.atom 2) (.pow (.atom 0) 2)) (.add (.add (.sub (.add (.mul (.mul (.mul (.neg (.lit 96)) (.atom 41)) (.atom 42)) (.pow (.atom 52) 4)) (.mul (.mul (.lit 1020) (.pow (.atom 41) 2)) (.pow (.atom 52) 4))) (.mul (.mul (.mul (.lit 2304) (.atom 41)) (.pow (.atom 52) 3)) (.atom 53))) (.mul (.mul (.lit 1536) (.pow (.atom 52) 2)) (.pow (.atom 53) 2))) (.add (.sub (.add (.mul (.mul (.mul (.neg (.lit 1152)) (.atom 42)) (.pow (.atom 52) 3)) (.atom 53)) (.mul (.mul (.mul (.lit 192) (.atom 2)) (.atom 3)) (.pow (.atom 52) 4))) (.mul (.mul (.lit 192) (.atom 43)) (.pow (.atom 52) 4))) (.mul (.mul (.lit 768) (.pow (.atom 42) 2)) (.pow (.atom 52) 4))))))


noncomputable def total : PackT.Data :=
  (((((runCode comb0).mul CellsV.snap13635).plus ((runCode comb1).mul (cacheV 1))).plus
    ((runCode comb2).mul (cacheV 2))).plus ((runCode comb3).mul (cacheV 3))).plus
    ((runCode comb4).mul (cacheV 4))

theorem totalCorrect (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 total := by
  have v := cached r rows 9
  have z : runCode (equationsT1 9) = CellsV.snap13635 := CellsV.valueX0V
  rw [←cacheV_correct,z] at v
  have u := ((( (runCode_spec h r comb0).mul v).plus
    ((runCode_spec h r comb1).mul (cached r rows 1))).plus
    ((runCode_spec h r comb2).mul (cached r rows 2))).plus
    ((runCode_spec h r comb3).mul (cached r rows 3))
  have a := u.plus ((runCode_spec h r comb4).mul (cached r rows 4))
  simp only [mul_zero,add_zero] at a
  exact a

theorem checkJ : check 2 6 3 ((runCode combTop).plus total.neg) = true := by decide +kernel

theorem topRead (h : Ready u m) (r : Remaining) :
    readW0q h r combTop = (((((((((-828)*((W h)^3))*((torque h)^2))*(δ (torque h)))+(((312*((W h)^2))*(torque h))*((δ (torque h))^2)))+((156*((W h)^4))*((torque h)^3)))+(((((48*(realInclusion m.a))*(realInclusion m.b))*(W h))*(X h))*((torque h)^3)))+(((((((234*(realInclusion m.a))*(realInclusion m.b))*((W h)^2))*((torque h)^3))-(((((696*(realInclusion m.a))*(realInclusion m.b))*(W h))*((torque h)^2))*(δ (torque h))))+(((84*((W h)^3))*(X h))*((torque h)^3)))+(((24*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((torque h)^3))))+(((realInclusion m.a)/((k h)^2))*((((((((-96)*(W h))*(X h))*((torque h)^4))+((1020*((W h)^2))*((torque h)^4)))-(((2304*(W h))*((torque h)^3))*(δ (torque h))))+((1536*((torque h)^2))*((δ (torque h))^2)))+(((((((-1152)*(X h))*((torque h)^3))*(δ (torque h)))+(((192*(realInclusion m.a))*(realInclusion m.b))*((torque h)^4)))-((192*(δ (X h)))*((torque h)^4)))+((768*((X h)^2))*((torque h)^4)))))) := by
  have e : readW0q h r combTop = (((((((((-((828:ℕ):K))*((W h)^3))*((torque h)^2))*(δ (torque h)))+(((((312:ℕ):K)*((W h)^2))*(torque h))*((δ (torque h))^2)))+((((156:ℕ):K)*((W h)^4))*((torque h)^3)))+(((((((48:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(W h))*(X h))*((torque h)^3)))+(((((((((234:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((W h)^2))*((torque h)^3))-(((((((696:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(W h))*((torque h)^2))*(δ (torque h))))+(((((84:ℕ):K)*((W h)^3))*(X h))*((torque h)^3)))+(((((24:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((torque h)^3))))+(((realInclusion m.a)/((k h)^2))*((((((((-((96:ℕ):K))*(W h))*(X h))*((torque h)^4))+((((1020:ℕ):K)*((W h)^2))*((torque h)^4)))-(((((2304:ℕ):K)*(W h))*((torque h)^3))*(δ (torque h))))+((((1536:ℕ):K)*((torque h)^2))*((δ (torque h))^2)))+(((((((-((1152:ℕ):K))*(X h))*((torque h)^3))*(δ (torque h)))+(((((192:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((torque h)^4)))-((((192:ℕ):K)*(δ (X h)))*((torque h)^4)))+((((768:ℕ):K)*((X h)^2))*((torque h)^4)))))) := rfl
  simpa only [Nat.cast_ofNat] using e

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
