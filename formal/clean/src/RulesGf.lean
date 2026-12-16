import MethodGf

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

noncomputable def ruleTwofrac (j : ℕ) : Term55 :=
  if j=9 then (.sub (.mul (.lit 3) (.atom 6)) (.div (.mul (.pow (.atom 2) 2) (.atom 11)) (.pow (.atom 0) 2))) else
  if j=15 then (.lit 0) else
  if j=16 then (.lit 0) else
  if j=17 then (.mul (.div (.lit 2) (.lit 3)) (.atom 2)) else
  if j=18 then (.sub (.neg (.lit 21)) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.mul (.lit 2) (.atom 0)))) else
  if j=19 then (.lit 0) else
  if j=20 then (.add (.div (.mul (.lit 19) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def ruleTwounit (j : ℕ) : Term55 :=
  if j=9 then (.sub (.mul (.lit 3) (.atom 6)) (.div (.mul (.pow (.atom 2) 2) (.atom 11)) (.pow (.atom 0) 2))) else
  if j=14 then (.div (.lit 2) (.lit 3)) else
  if j=15 then (.lit 1) else
  if j=16 then (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.mul (.sub (.lit 2) (.div (.lit 2) (.lit 3))) (.atom 2))) else
  if j=17 then (.mul (.div (.lit 2) (.lit 3)) (.atom 2)) else
  if j=18 then (.sub (.neg (.lit 21)) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.mul (.lit 2) (.atom 0)))) else
  if j=19 then (.lit 0) else
  if j=20 then (.add (.div (.mul (.lit 19) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def ruleSevenfrac (j : ℕ) : Term55 :=
  if j=9 then (.sub (.mul (.lit 3) (.atom 6)) (.div (.mul (.pow (.atom 2) 2) (.atom 11)) (.pow (.atom 0) 2))) else
  if j=15 then (.lit 0) else
  if j=16 then (.lit 0) else
  if j=17 then (.mul (.div (.lit 7) (.lit 16)) (.atom 2)) else
  if j=18 then (.sub (.div (.neg (.lit 409)) (.lit 64)) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.mul (.lit 2) (.atom 0)))) else
  if j=19 then (.lit 0) else
  if j=20 then (.add (.div (.mul (.div (.lit 117) (.lit 16)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def ruleSevenunit (j : ℕ) : Term55 :=
  if j=9 then (.sub (.mul (.lit 3) (.atom 6)) (.div (.mul (.pow (.atom 2) 2) (.atom 11)) (.pow (.atom 0) 2))) else
  if j=14 then (.div (.lit 7) (.lit 16)) else
  if j=15 then (.lit 1) else
  if j=16 then (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.mul (.sub (.lit 2) (.div (.lit 7) (.lit 16))) (.atom 2))) else
  if j=17 then (.mul (.div (.lit 7) (.lit 16)) (.atom 2)) else
  if j=18 then (.sub (.div (.neg (.lit 409)) (.lit 64)) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.mul (.lit 2) (.atom 0)))) else
  if j=19 then (.lit 0) else
  if j=20 then (.add (.div (.mul (.div (.lit 117) (.lit 16)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j


end QSR.Integration.Ord.AxisField.Lower.FastGf
