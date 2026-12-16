import TaylorTT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTT
open FaceZ





open Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

def Input (σ : ℕ→F) (d : Vec) : Prop := ∀ i, PackT.Correct σ (σ i) (d i)

theorem base (σ : ℕ→F) : Input σ PackT.Data.atom := PackT.Correct.atom _

noncomputable def slot (L w x t : ℕ→F) (X H l D M N J : F) (i : ℕ) : F :=
  if i=0 then w 0 else if i=1 then X else if i=2 then L 3 else
  if i=3 then H else if i=4 then l else if i=5 then D else if i=6 then M else
  if i=7 then N else if i=8 then L 3*L 11/L 2 else if i=9 then L 10 else
  if i=10 then L 3*L 15/L 2 else if i=11 then L 3*t 0 else
  if i≤15 then L 3^(2*(i-11))*w (i-11)/w 0 else
  if i≤19 then L 3^(2*(i-15))*x (i-15)/w 0 else
  if i≤23 then L 3^(2*(i-19)+1)*t (i-19) else J

noncomputable def compress (d : Vec) : Vec := fun i =>
  if i=6 then run d (.neg (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2))) else d i

noncomputable def lab (d : Vec) (i : ℕ) : PackT.Data :=
  if i=2 then run d (.div (.mul (.neg (.lit 1)) (.pow (.atom 0) 2)) (.atom 2)) else
  if i=3 then run d (.atom 2) else
  if i=4 then run d (.div (.atom 4) (.atom 2)) else
  if i=5 then run d (.div (.atom 3) (.atom 2)) else
  if i=6 then run d (.div (.add (.neg (.lit 2)) (.add (.atom 4) (.atom 1))) (.lit 2)) else
  if i=7 then run d (.lit 0) else
  if i=8 then run d (.div (.mul (.pow (.atom 0) 2) (.add (.lit 4) (.add (.mul (.neg (.lit 1)) (.atom 4)) (.mul (.neg (.lit 1)) (.atom 1))))) (.mul (.lit 2) (.pow (.atom 2) 2))) else
  if i=9 then run d (.div (.add (.add (.lit 10) (.mul (.lit 2) (.atom 3))) (.add (.mul (.neg (.lit 4)) (.atom 8)) (.add (.mul (.neg (.lit 4)) (.atom 4)) (.mul (.neg (.lit 3)) (.atom 1))))) (.lit 4)) else
  if i=10 then run d (.atom 9) else
  if i=11 then run d (.div (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 8))) (.pow (.atom 2) 2)) else
  if i=12 then run d (.div (.add (.add (.lit 104) (.add (.mul (.lit 12) (.atom 5)) (.mul (.lit 12) (.atom 3)))) (.add (.mul (.neg (.lit 36)) (.atom 4)) (.add (.mul (.neg (.lit 24)) (.atom 8)) (.mul (.neg (.lit 27)) (.atom 1))))) (.lit 12)) else
  if i=13 then run d (.add (.atom 10) (.mul (.lit 3) (.atom 9))) else
  if i=14 then run d (.div (.add (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 5))) (.mul (.neg (.lit 4)) (.mul (.pow (.atom 0) 2) (.atom 8)))) (.pow (.atom 2) 2)) else
  if i=15 then run d (.div (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 10))) (.pow (.atom 2) 2)) else
  if i=16 then run d (.div (.atom 7) (.pow (.atom 2) 2)) else
  .bad

noncomputable def placeW (d : Vec) (i : ℕ) : PackT.Data :=
  if i=0 then run d (.atom 0) else
  if i=1 then run d (.div (.mul (.atom 0) (.atom 12)) (.pow (.atom 2) 2)) else
  if i=2 then run d (.div (.mul (.atom 0) (.atom 13)) (.pow (.atom 2) 4)) else
  if i=3 then run d (.div (.mul (.atom 0) (.atom 14)) (.pow (.atom 2) 6)) else
  if i=4 then run d (.div (.mul (.atom 0) (.atom 15)) (.pow (.atom 2) 8)) else
  .bad

noncomputable def placeX (d : Vec) (i : ℕ) : PackT.Data :=
  if i=0 then run d (.div (.atom 0) (.lit 2)) else
  if i=1 then run d (.div (.mul (.atom 0) (.atom 16)) (.pow (.atom 2) 2)) else
  if i=2 then run d (.div (.mul (.atom 0) (.atom 17)) (.pow (.atom 2) 4)) else
  if i=3 then run d (.div (.mul (.atom 0) (.atom 18)) (.pow (.atom 2) 6)) else
  if i=4 then run d (.div (.mul (.atom 0) (.atom 19)) (.pow (.atom 2) 8)) else
  .bad

noncomputable def placeT (d : Vec) (i : ℕ) : PackT.Data :=
  if i=0 then run d (.div (.atom 11) (.atom 2)) else
  if i=1 then run d (.div (.atom 20) (.pow (.atom 2) 3)) else
  if i=2 then run d (.div (.atom 21) (.pow (.atom 2) 5)) else
  if i=3 then run d (.div (.atom 22) (.pow (.atom 2) 7)) else
  if i=4 then run d (.div (.atom 23) (.pow (.atom 2) 9)) else
  .bad

noncomputable def slots (d : Vec) := mesh (lab d) (placeW d) (placeX d) (placeT d)
noncomputable def dW (d : Vec) := flow (lab d) (placeW d) (placeX d) (placeT d)

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
