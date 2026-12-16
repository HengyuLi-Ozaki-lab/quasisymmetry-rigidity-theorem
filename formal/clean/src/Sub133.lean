import Hom133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


noncomputable def ad133 : Form65 := .mul (.atom 9) (.atom 10)
noncomputable def j133 : Form65 :=
  .mul (.mul (.mul (.mul (.atom 2) (.atom 2)) (.atom 13)) (.atom 1)) (.atom 10)
noncomputable def rho133 : Form65 :=
  .mul (.mul (.mul (.mul (.lit 2) (.atom 2)) ad133) (.atom 13)) (.mul (.atom 1) (.atom 1))
noncomputable def t133 : Form65 :=
  .mul (.mul (.lit 2) ad133) (fp133 rho133 3)

noncomputable def jet133 (n : ℕ) (imag : Bool) (s r : Form65) : Form65 :=
  let q := fp133 rho133 (3-n)
  let p := Form65.mul (.mul ad133 j133) r
  if imag then .mul (.mul (.lit (-1)) (.atom 0)) (.mul q (.add s (.mul (.lit (-1)) p)))
  else .mul q (.add s p)

noncomputable def L133 (i : ℕ) : Form65 :=
  if i < 18 then
    if (2 ≤ i ∧ i ≤ 9) ∨ i=11 then .atom i else .lit 0
  else if i=18 then jet133 0 false (.lit 1) (.lit 1)
  else if i=19 then jet133 0 true (.lit 1) (.lit 1)
  else if i=20 then jet133 1 false (.lit 1) (.mul (.atom 1) (.atom 12))
  else if i=21 then jet133 1 true (.lit 1) (.mul (.atom 1) (.atom 12))
  else if i=22 then jet133 2 false (.mul (.atom 1) (.atom 14)) (.mul (.atom 1) (.atom 15))
  else if i=23 then jet133 2 true (.mul (.atom 1) (.atom 14)) (.mul (.atom 1) (.atom 15))
  else if i=24 then jet133 3 false (.mul (.atom 1) (.atom 16)) (.mul (.atom 1) (.atom 17))
  else if i=25 then jet133 3 true (.mul (.atom 1) (.atom 16)) (.mul (.atom 1) (.atom 17))
  else .atom i

noncomputable def multiplier133 (c b am n : ℕ) (imag : Bool) : Form65 :=
  let q : Form65 := .mul (.mul (.mul (.lit (c:ℤ)) (fp133 (.atom 2) b)) (fp133 (.atom 9) am))
    (.mul (.mul (.atom 13) (.mul (.atom 1) (.atom 1)))
      (.mul (fp133 (.mul (.lit 2) ad133) n) (fp133 rho133 (if n=6 then 14 else 2*n+1))))
  if imag then .mul (.atom 0) q else q

noncomputable def comp133 (lhs m rhs : Form65) : Form65 :=
  .add (hom133 t133 L133 lhs).2 (.mul (.lit (-1)) (.mul m rhs))

end QSR.Integration.Ord.AxisField.Lower

