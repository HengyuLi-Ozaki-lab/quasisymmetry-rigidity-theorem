import FinalGe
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
namespace CommonTE
open FaceZ





open Time0s Time0t EndW0r FastGe
variable {w x t : ℂ} {r : Remaining}

noncomputable def early (j : ℕ) : Term55 :=
  if j=15 then (.lit 0) else
  if j=16 then (.lit 0) else
  if j=17 then (.atom 2) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def atOne (j : ℕ) : Term55 :=
  if j=13 then (.sub (.sub (.div (.atom 3) (.lit 2)) (.div (.mul (.mul (.lit 2) (.atom 0)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.div (.mul (.atom 12) (.atom 1)) (.atom 2))) else
  if j=14 then (.lit 1) else
  if j=15 then (.lit 1) else
  if j=16 then (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.atom 2)) else
  if j=19 then (.add (.div (.mul (.atom 0) (.sub (.sub (.atom 18) (.lit 2)) (.mul (.lit 6) (.pow (.atom 1) 2)))) (.atom 2)) (.div (.mul (.atom 20) (.atom 2)) (.atom 0))) else
  if j=17 then (.atom 2) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j


end CommonTE
end QSR.Integration.Ord.AxisField.Lower
