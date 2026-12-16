import FeedGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

noncomputable def rule_frac (j : ℕ) : Term55 :=
  if j=15 then (.lit 0) else
  if j=16 then (.lit 0) else
  if j=17 then (.atom 2) else
  if j=18 then (.sub (.sub (.mul (.lit 30) (.pow (.atom 1) 2)) (.lit 1)) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.mul (.lit 2) (.atom 0)))) else
  if j=19 then (.lit 0) else
  if j=20 then (.add (.div (.mul (.sub (.lit 3) (.mul (.lit 24) (.pow (.atom 1) 2))) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def rule_whole (j : ℕ) : Term55 :=
  if j=14 then (.lit 1) else
  if j=15 then (.lit 1) else
  if j=16 then (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.atom 2)) else
  if j=17 then (.atom 2) else
  if j=18 then (.sub (.sub (.mul (.lit 30) (.pow (.atom 1) 2)) (.lit 1)) (.div (.mul (.pow (.atom 2) 2) (.atom 3)) (.mul (.lit 2) (.atom 0)))) else
  if j=19 then (.lit 0) else
  if j=20 then (.add (.div (.mul (.sub (.lit 3) (.mul (.lit 24) (.pow (.atom 1) 2))) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j


end QSR.Integration.Ord.AxisField.Lower.FastGe
