import FinalAB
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




noncomputable def hub (m : Mark Ω B Ψ) (r : Remaining) : K :=
  (4+2*realInclusion (r.p₂ 0)-realInclusion m.b*realInclusion m.lam)/4
noncomputable def hubT : Term55 := (.div (.sub (.add (.lit 4) (.mul (.lit 2) (.atom 6))) (.mul (.atom 3) (.atom 4))) (.lit 4))

noncomputable def tag0 : Term55 := (.add (.sub (.mul (.mul (.lit 2) (.atom 3)) (.atom 8)) (.mul (.mul (.atom 2) (.atom 3)) (.atom 4))) (.mul (.lit 4) (.atom 2)))

theorem readtag0 (h : Ready u m) (r : Remaining) :
    readW0q h r tag0 = ((((2*(realInclusion m.b))*(realInclusion (r.p₂ 2)))-(((realInclusion m.a)*(realInclusion m.b))*(realInclusion m.lam)))+(4*(realInclusion m.a))) := by
  have z : readW0q h r tag0 = ((((((2:ℕ):K)*(realInclusion m.b))*(realInclusion (r.p₂ 2)))-(((realInclusion m.a)*(realInclusion m.b))*(realInclusion m.lam)))+(((4:ℕ):K)*(realInclusion m.a))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag1 : Term55 := (.atom 7)

theorem readtag1 (h : Ready u m) (r : Remaining) :
    readW0q h r tag1 = (realInclusion (r.p₂ 1)) := by
  have z : readW0q h r tag1 = (realInclusion (r.p₂ 1)) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag2 : Term55 := (.sub (.sub (.mul (.atom 2) (.atom 13)) (.mul (.mul (.lit 3) (.atom 2)) (.atom 10))) (.mul (.atom 3) (.atom 15)))

theorem readtag2 (h : Ready u m) (r : Remaining) :
    readW0q h r tag2 = ((((realInclusion m.a)*(realInclusion (r.f₃ 1)))-((3*(realInclusion m.a))*(realInclusion (r.m₂ 1))))-((realInclusion m.b)*(realInclusion (r.f₃ 3)))) := by
  have z : readW0q h r tag2 = ((((realInclusion m.a)*(realInclusion (r.f₃ 1)))-((((3:ℕ):K)*(realInclusion m.a))*(realInclusion (r.m₂ 1))))-((realInclusion m.b)*(realInclusion (r.f₃ 3)))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag3 : Term55 := (.sub (.add (.sub (.sub (.mul (.mul (.atom 5) (.atom 2)) (.atom 3)) (.mul (.mul (.lit 2) (.atom 2)) (.atom 6))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 9))) (.mul (.lit 4) (.atom 2))) (.mul (.mul (.lit 2) (.atom 3)) (.atom 11)))

theorem readtag3 (h : Ready u m) (r : Remaining) :
    readW0q h r tag3 = (((((((realInclusion r.K₀)*(realInclusion m.a))*(realInclusion m.b))-((2*(realInclusion m.a))*(realInclusion (r.p₂ 0))))-((2*(realInclusion m.a))*(realInclusion (r.m₂ 0))))+(4*(realInclusion m.a)))-((2*(realInclusion m.b))*(realInclusion (r.m₂ 2)))) := by
  have z : readW0q h r tag3 = (((((((realInclusion r.K₀)*(realInclusion m.a))*(realInclusion m.b))-((((2:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 0))))-((((2:ℕ):K)*(realInclusion m.a))*(realInclusion (r.m₂ 0))))+(((4:ℕ):K)*(realInclusion m.a)))-((((2:ℕ):K)*(realInclusion m.b))*(realInclusion (r.m₂ 2)))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def tag4 : Term55 := (.add (.sub (.sub (.sub (.sub (.sub (.add (.mul (.mul (.lit 6) (.atom 2)) (.atom 12)) (.mul (.mul (.mul (.lit 3) (.atom 2)) (.atom 3)) (.atom 4))) (.mul (.mul (.lit 12) (.atom 2)) (.pow hubT 2))) (.mul (.mul (.lit 8) (.atom 2)) hubT)) (.mul (.mul (.lit 12) (.atom 2)) (.atom 9))) (.mul (.lit 18) (.atom 2))) (.mul (.mul (.lit 6) (.atom 3)) (.atom 14))) (.mul (.mul (.lit 24) (.atom 3)) (.atom 11)))

theorem readtag4 (h : Ready u m) (r : Remaining) :
    readW0q h r tag4 = (((((((((6*(realInclusion m.a))*(realInclusion (r.f₃ 0)))+(((3*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam)))-((12*(realInclusion m.a))*((hub m r)^2)))-((8*(realInclusion m.a))*(hub m r)))-((12*(realInclusion m.a))*(realInclusion (r.m₂ 0))))-(18*(realInclusion m.a)))-((6*(realInclusion m.b))*(realInclusion (r.f₃ 2))))+((24*(realInclusion m.b))*(realInclusion (r.m₂ 2)))) := by
  have z : readW0q h r tag4 = (((((((((((6:ℕ):K)*(realInclusion m.a))*(realInclusion (r.f₃ 0)))+(((((3:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam)))-((((12:ℕ):K)*(realInclusion m.a))*((hub m r)^2)))-((((8:ℕ):K)*(realInclusion m.a))*(hub m r)))-((((12:ℕ):K)*(realInclusion m.a))*(realInclusion (r.m₂ 0))))-(((18:ℕ):K)*(realInclusion m.a)))-((((6:ℕ):K)*(realInclusion m.b))*(realInclusion (r.f₃ 2))))+((((24:ℕ):K)*(realInclusion m.b))*(realInclusion (r.m₂ 2)))) := rfl
  simpa only [Nat.cast_ofNat] using z

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
