import FeedGy
import MethodGf
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionGz
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe FastGf PackT
open ReadingTi ReadingTi.Reader
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 980000000
set_option maxRecDepth 380000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}

noncomputable def assign (a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ) (j : ℕ) : ℂ :=
  if j=0 then a else
  if j=1 then t else
  if j=2 then w else
  if j=3 then l else
  if j=4 then Kc else
  if j=5 then M else
  if j=6 then N else
  if j=7 then A else
  if j=8 then m0 else
  if j=9 then m1 else
  if j=10 then m2 else
  if j=11 then f0 else
  if j=12 then f1 else
  if j=13 then f2 else
  if j=14 then f3 else
  0

noncomputable def paramLo (j : ℕ) : Term55 :=
  if j=1 then (.atom 0) else
  if j=2 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  if j=3 then (.atom 3) else
  if j=4 then (.atom 4) else
  if j=5 then (.sub (.div (.neg (.lit 8)) (.lit 3)) (.div (.mul (.atom 3) (.pow (.atom 2) 2)) (.mul (.lit 2) (.atom 0)))) else
  if j=6 then (.lit 0) else
  if j=7 then (.add (.div (.mul (.neg (.lit 4)) (.pow (.atom 0) 2)) (.mul (.lit 3) (.pow (.atom 2) 2))) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=8 then (.atom 8) else
  if j=9 then (.atom 9) else
  if j=10 then (.atom 10) else
  if j=11 then (.atom 11) else
  if j=12 then (.atom 12) else
  if j=13 then (.atom 13) else
  if j=14 then (.atom 14) else
  .lit 0

noncomputable def lawLo : Scheme where
  flag := false
  lo := (.div (.lit 3) (.lit 5))
  hi := (.div (.lit 6) (.lit 5))
  pars := paramLo
  shear := Cell.terms (.atom 2) (.lit 0) (.lit 0) (.lit 0)
  speed := Cell.terms (.atom 2) (.lit 0) (.mul (.atom 7) (.atom 2)) (.mul (.atom 5) (.atom 2))
  twist := Cell.terms (.atom 1) (.lit 0) (.div (.mul (.mul (.neg (.lit 5)) (.atom 7)) (.atom 1)) (.lit 6)) (.mul (.atom 6) (.atom 1))

noncomputable def paramHi (j : ℕ) : Term55 :=
  if j=1 then (.atom 0) else
  if j=2 then (.div (.neg (.pow (.atom 2) 2)) (.atom 0)) else
  if j=3 then (.atom 3) else
  if j=4 then (.atom 4) else
  if j=5 then (.sub (.div (.neg (.lit 7)) (.lit 12)) (.div (.mul (.atom 3) (.pow (.atom 2) 2)) (.mul (.lit 2) (.atom 0)))) else
  if j=6 then (.lit 0) else
  if j=7 then (.add (.div (.mul (.lit 13) (.pow (.atom 0) 2)) (.mul (.lit 12) (.pow (.atom 2) 2))) (.div (.mul (.atom 0) (.atom 3)) (.lit 2))) else
  if j=8 then (.add (.sub (.div (.lit 5) (.lit 3)) (.div (.mul (.pow (.atom 2) 2) (.sub (.atom 4) (.atom 3))) (.mul (.lit 2) (.atom 0)))) (.div (.mul (.atom 10) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) else
  if j=9 then (.atom 9) else
  if j=10 then (.atom 10) else
  if j=11 then (.add (.sub (.sub (.add (.div (.mul (.atom 4) (.pow (.atom 2) 2)) (.mul (.lit 2) (.atom 0))) (.div (.lit 43) (.lit 8))) (.div (.mul (.mul (.lit 3) (.pow (.atom 2) 2)) (.sub (.atom 4) (.atom 3))) (.mul (.lit 2) (.atom 0)))) (.div (.mul (.atom 13) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) (.div (.mul (.mul (.lit 6) (.atom 10)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) else
  if j=12 then (.sub (.mul (.lit 3) (.atom 9)) (.div (.mul (.atom 14) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) else
  if j=13 then (.atom 13) else
  if j=14 then (.atom 14) else
  .lit 0

noncomputable def lawHi : Scheme where
  flag := true
  lo := (.div (.lit 3) (.lit 2))
  hi := (.div (.lit 5) (.lit 2))
  pars := paramHi
  shear := Cell.terms (.atom 2) (.div (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.atom 1)) (.atom 2)) (.lit 0) (.div (.mul (.mul (.mul (.neg (.lit 4)) (.atom 7)) (.atom 0)) (.atom 1)) (.atom 2))
  speed := Cell.terms (.atom 2) (.div (.mul (.mul (.neg (.lit 7)) (.atom 0)) (.atom 1)) (.mul (.lit 6) (.atom 2))) (.mul (.atom 7) (.atom 2)) (.div (.mul (.mul (.atom 5) (.atom 0)) (.atom 1)) (.atom 2))
  twist := Cell.terms (.atom 1) (.add (.div (.mul (.lit 5) (.atom 0)) (.mul (.lit 24) (.pow (.atom 2) 2))) (.div (.atom 3) (.lit 2))) (.mul (.mul (.neg (.lit 2)) (.atom 7)) (.atom 1)) (.div (.mul (.atom 6) (.atom 0)) (.pow (.atom 2) 2))

end QSR.Integration.Ord.AxisField.Lower.FractionGz
