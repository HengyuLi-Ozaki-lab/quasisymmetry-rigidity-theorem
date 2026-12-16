import Last1D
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

noncomputable def flatF : Term55 := (.sub (.add (.mul (.neg (.atom 2)) (.atom 9)) (.mul (.lit 30) (.atom 2))) (.mul (.atom 3) (.add (.sub (.mul (.atom 2) (.atom 4)) (.mul (.lit 4) (.atom 14))) (.mul (.lit 17) (.atom 11)))))

theorem readflatF (h : Ready u m) (r : Remaining) :
    readW0q h r flatF = ((((-(realInclusion m.a))*(realInclusion (r.m₂ 0)))+(30*(realInclusion m.a)))-((realInclusion m.b)*((((realInclusion m.a)*(realInclusion m.lam))-(4*(realInclusion (r.f₃ 2))))+(17*(realInclusion (r.m₂ 2)))))) := by
  have z : readW0q h r flatF = ((((-(realInclusion m.a))*(realInclusion (r.m₂ 0)))+(((30:ℕ):K)*(realInclusion m.a)))-((realInclusion m.b)*((((realInclusion m.a)*(realInclusion m.lam))-(((4:ℕ):K)*(realInclusion (r.f₃ 2))))+(((17:ℕ):K)*(realInclusion (r.m₂ 2)))))) := rfl
  simpa only [Nat.cast_ofNat] using z

variable {r : Remaining} {T : ℂ}
theorem flat (h : Ready u m) (u' : Profile m r T) :
    PackT.Correct (symbolW0q h r) 0 (runCode flatF) := by
  have z := runCode_spec h r flatF
  rw [readflatF] at z
  convert z using 1
  have e := congrArg (algebraMap ℂ K) (div_eq_zero_iff.mp u'.force0 |>.resolve_right
    (mul_ne_zero (show (2:ℂ)≠0 by norm_num) (nc m)))
  simp only [evalInc,map_sub,map_ofNat,map_mul,map_add,map_zero] at *
  linear_combination -e

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
