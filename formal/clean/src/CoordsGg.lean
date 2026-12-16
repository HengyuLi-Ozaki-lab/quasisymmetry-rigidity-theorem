import CutGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {w : ResidueField O}

noncomputable def actualJet (i : ℕ) : Term55 :=
  if i=0 then (.div (.mul (.mul (.lit 32) (.atom 3)) (.mul (.atom 1) (.pow (.atom 2) 2))) (.atom 0)) else
  if i=1 then (.atom 0) else
  if i=2 then (.div (.mul (.neg (.lit 1)) (.pow (.atom 2) 2)) (.atom 0)) else
  if i=3 then (.div (.mul (.lit 4800853970461) (.atom 0)) (.mul (.lit 242185917600) (.pow (.atom 2) 2))) else
  if i=4 then (.div (.mul (.lit 11579447152388107) (.atom 0)) (.mul (.lit 184061297376000) (.pow (.atom 2) 2))) else
  if i=5 then (.div (.neg (.lit 3948146364893)) (.lit 242185917600)) else
  if i=6 then (.lit 0) else
  if i=7 then (.div (.mul (.lit 8342823015361) (.pow (.atom 0) 2)) (.mul (.lit 484371835200) (.pow (.atom 2) 2))) else
  if i=8 then (.add (.div (.lit 4231012866028891) (.lit 1963320505344000)) (.div (.mul (.atom 4) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))) else
  if i=9 then (.atom 5) else
  if i=10 then (.atom 4) else
  if i=11 then (.add (.div (.lit 114594591749028803) (.lit 2944980758016000)) (.div (.mul (.pow (.atom 2) 2) (.add (.mul (.neg (.lit 1)) (.atom 7)) (.mul (.lit 6) (.atom 4)))) (.pow (.atom 0) 2))) else
  if i=12 then (.add (.mul (.lit 3) (.atom 5)) (.div (.mul (.neg (.lit 1)) (.mul (.atom 6) (.pow (.atom 2) 2))) (.pow (.atom 0) 2))) else
  if i=13 then (.atom 7) else
  if i=14 then (.atom 6) else
  if i=15 then (.atom 8) else
  if i=16 then (.mul (.atom 9) (.atom 2)) else
  if i=17 then (.mul (.atom 10) (.atom 2)) else
  if i=18 then (.mul (.atom 11) (.pow (.atom 2) 2)) else
  if i=19 then (.mul (.atom 12) (.pow (.atom 2) 3)) else
  if i=20 then (.mul (.atom 13) (.pow (.atom 2) 4)) else
  if i=21 then (.mul (.atom 14) (.pow (.atom 2) 5)) else
  if i=22 then (.mul (.atom 15) (.atom 1)) else
  if i=23 then (.mul (.atom 16) (.mul (.atom 2) (.atom 1))) else
  if i=24 then (.mul (.atom 17) (.mul (.atom 1) (.pow (.atom 2) 2))) else
  if i=25 then (.mul (.atom 18) (.mul (.atom 1) (.pow (.atom 2) 3))) else
  (.mul (.atom 19) (.mul (.atom 1) (.pow (.atom 2) 4)))
noncomputable def unitJet (i : ℕ) : Term55 :=
  if i=0 then (.atom 3) else
  if i=1 then (.div (.mul (.neg (.lit 1)) (.pow (.atom 2) 6)) (.pow (.atom 0) 2)) else
  if i=2 then (.div (.mul (.pow (.atom 2) 2) (.add (.atom 7) (.mul (.neg (.lit 4)) (.atom 4)))) (.pow (.atom 0) 2)) else
  if i=3 then (.div (.mul (.atom 8) (.pow (.atom 2) 4)) (.pow (.atom 0) 2)) else
  if i=4 then (.atom 9) else
  if i=5 then (.atom 10) else
  if i=6 then (.atom 11) else
  if i=7 then (.atom 12) else
  if i=8 then (.atom 13) else
  if i=9 then (.atom 14) else
  if i=10 then (.atom 15) else
  if i=11 then (.atom 16) else
  if i=12 then (.atom 17) else
  if i=13 then (.atom 18) else
  (.atom 19)
noncomputable def squareJet : Term55 := (.add (.div (.neg (.lit 1)) (.lit 32)) (.pow (.atom 1) 2))

end QSR.Integration.Ord.AxisField.Lower.FastGg
