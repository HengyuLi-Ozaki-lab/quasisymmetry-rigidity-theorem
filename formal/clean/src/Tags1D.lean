import Poly1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

noncomputable def tag5 : Term55 := (.sub (.mul (.lit 2) (.atom 6)) (.mul (.atom 3) (.atom 4)))

theorem readtag5 (h : Ready u m) (r : Remaining) :
    readW0q h r tag5 = ((2*(realInclusion (r.p₂ 0)))-((realInclusion m.b)*(realInclusion m.lam))) := by
  have z : readW0q h r tag5 = ((((2:ℕ):K)*(realInclusion (r.p₂ 0)))-((realInclusion m.b)*(realInclusion m.lam))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag6 : Term55 := (.sub (.atom 42) (.atom 41))

theorem readtag6 (h : Ready u m) (r : Remaining) :
    readW0q h r tag6 = ((X h)-(W h)) := by
  have z : readW0q h r tag6 = ((X h)-(W h)) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag7 : Term55 := (.add (.add (.atom 43) (.pow (.atom 41) 2)) (.mul (.atom 2) (.atom 3)))

theorem readtag7 (h : Ready u m) (r : Remaining) :
    readW0q h r tag7 = (((δ (X h))+((W h)^2))+((realInclusion m.a)*(realInclusion m.b))) := by
  have z : readW0q h r tag7 = (((δ (X h))+((W h)^2))+((realInclusion m.a)*(realInclusion m.b))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag8 : Term55 := (.sub (.atom 44) (.mul (.mul (.lit 2) (.atom 41)) (.add (.pow (.atom 41) 2) (.mul (.atom 2) (.atom 3)))))

theorem readtag8 (h : Ready u m) (r : Remaining) :
    readW0q h r tag8 = ((δ (δ (X h)))-((2*(W h))*(((W h)^2)+((realInclusion m.a)*(realInclusion m.b))))) := by
  have z : readW0q h r tag8 = ((δ (δ (X h)))-((((2:ℕ):K)*(W h))*(((W h)^2)+((realInclusion m.a)*(realInclusion m.b))))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag9 : Term55 := (.add (.atom 45) (.mul (.mul (.lit 2) (.add (.pow (.atom 41) 2) (.mul (.atom 2) (.atom 3)))) (.add (.mul (.lit 3) (.pow (.atom 41) 2)) (.mul (.atom 2) (.atom 3)))))

theorem readtag9 (h : Ready u m) (r : Remaining) :
    readW0q h r tag9 = ((δ (δ (δ (X h))))+((2*(((W h)^2)+((realInclusion m.a)*(realInclusion m.b))))*((3*((W h)^2))+((realInclusion m.a)*(realInclusion m.b))))) := by
  have z : readW0q h r tag9 = ((δ (δ (δ (X h))))+((((2:ℕ):K)*(((W h)^2)+((realInclusion m.a)*(realInclusion m.b))))*((((3:ℕ):K)*((W h)^2))+((realInclusion m.a)*(realInclusion m.b))))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag10 : Term55 := (.sub (.mul (.mul (.lit 2) (.mul (.atom 2) (.atom 3))) (.sub (.atom 54) (.mul (.atom 41) (.atom 53)))) (.mul (.sub (.sub (.mul (.lit 30) (.atom 2)) (.mul (.atom 2) (.atom 9))) (.mul (.atom 3) (.add (.sub (.mul (.atom 2) (.atom 4)) (.mul (.lit 4) (.atom 14))) (.mul (.lit 17) (.atom 11))))) (.add (.pow (.atom 41) 2) (.mul (.atom 2) (.atom 3)))))

theorem readtag10 (h : Ready u m) (r : Remaining) :
    readW0q h r tag10 = (((2*((realInclusion m.a)*(realInclusion m.b)))*((δ (δ (torque h)))-((W h)*(δ (torque h)))))-((((30*(realInclusion m.a))-((realInclusion m.a)*(realInclusion (r.m₂ 0))))-((realInclusion m.b)*((((realInclusion m.a)*(realInclusion m.lam))-(4*(realInclusion (r.f₃ 2))))+(17*(realInclusion (r.m₂ 2))))))*(((W h)^2)+((realInclusion m.a)*(realInclusion m.b))))) := by
  have z : readW0q h r tag10 = (((((2:ℕ):K)*((realInclusion m.a)*(realInclusion m.b)))*((δ (δ (torque h)))-((W h)*(δ (torque h)))))-((((((30:ℕ):K)*(realInclusion m.a))-((realInclusion m.a)*(realInclusion (r.m₂ 0))))-((realInclusion m.b)*((((realInclusion m.a)*(realInclusion m.lam))-(((4:ℕ):K)*(realInclusion (r.f₃ 2))))+(((17:ℕ):K)*(realInclusion (r.m₂ 2))))))*(((W h)^2)+((realInclusion m.a)*(realInclusion m.b))))) := rfl
  simpa only [Nat.cast_ofNat] using z

variable {r : Remaining}

structure Solo (m : Mark Ω B Ψ) (r : Remaining) : Prop extends Tags m r where
  slope_one : SmallAB.slope m r = 1

theorem Solo.zero5 (u' : Solo m r) (h : Ready u m) :
    PackT.Correct (symbolW0q h r) 0 (runCode tag5) := by
  have z := runCode_spec h r tag5
  rw [readtag5] at z
  convert z using 1
  have a := u'.val
  rw [u'.slope_one,map_one] at a
  unfold hub at a
  linear_combination -4*a

structure Early (h : Ready u m) (O : ValuationSubring K) (r : Remaining) : Prop where
  v6 : Small h O r tag6
  v7 : Small h O r tag7
  v8 : Small h O r tag8
  v9 : Small h O r tag9

structure Late (h : Ready u m) (O : ValuationSubring K) (r : Remaining) : Prop extends Early h O r where
  v10 : Small h O r tag10

end QSR.Integration.Ord.AxisField.Lower.Bounded1
