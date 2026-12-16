import MethodGf

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


noncomputable def cb (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) :=
  ((m.a:ℂ)*m.lam-2*r.p₂ 2)*w^2/(m.a:ℂ)^2
noncomputable def cd (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) :=
  w*((r.f₃ 1:ℂ)-3*r.m₂ 1+w^2*r.f₃ 3/(m.a:ℂ)^2)/m.a
noncomputable def ruleTwofrac (j : ℕ) : Term55 :=
  if j=15 then (.lit 0) else
  if j=16 then (.lit 0) else
  if j=17 then (.mul (.div (.lit 2) (.lit 3)) (.atom 2)) else
  if j=18 then (.sub (.neg (.lit 2)) (.div (.mul (.pow (.atom 2) 2) (.atom 20)) (.pow (.atom 0) 2))) else
  if j=19 then (.lit 0) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def ruleTwounit (j : ℕ) : Term55 :=
  if j=14 then (.div (.lit 2) (.lit 3)) else
  if j=15 then (.lit 1) else
  if j=16 then (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.mul (.sub (.lit 2) (.div (.lit 2) (.lit 3))) (.atom 2))) else
  if j=17 then (.mul (.div (.lit 2) (.lit 3)) (.atom 2)) else
  if j=18 then (.sub (.neg (.lit 2)) (.div (.mul (.pow (.atom 2) 2) (.atom 20)) (.pow (.atom 0) 2))) else
  if j=19 then (.lit 0) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def ruleSevenfrac (j : ℕ) : Term55 :=
  if j=15 then (.lit 0) else
  if j=16 then (.lit 0) else
  if j=17 then (.mul (.div (.lit 7) (.lit 16)) (.atom 2)) else
  if j=18 then (.sub (.div (.lit 59) (.lit 64)) (.div (.mul (.pow (.atom 2) 2) (.atom 20)) (.pow (.atom 0) 2))) else
  if j=19 then (.lit 0) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j

noncomputable def ruleSevenunit (j : ℕ) : Term55 :=
  if j=14 then (.div (.lit 7) (.lit 16)) else
  if j=15 then (.lit 1) else
  if j=16 then (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.mul (.sub (.lit 2) (.div (.lit 7) (.lit 16))) (.atom 2))) else
  if j=17 then (.mul (.div (.lit 7) (.lit 16)) (.atom 2)) else
  if j=18 then (.sub (.div (.lit 59) (.lit 64)) (.div (.mul (.pow (.atom 2) 2) (.atom 20)) (.pow (.atom 0) 2))) else
  if j=19 then (.lit 0) else
  if j=21 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  .atom j


end QSR.Integration.Ord.AxisField.Lower.FastTc
