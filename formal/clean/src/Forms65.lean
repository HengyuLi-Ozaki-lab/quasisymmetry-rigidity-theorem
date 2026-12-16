import Start65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
inductive Form65 where
  | lit (z : ℤ)
  | atom (i : ℕ)
  | add (f g : Form65)
  | mul (f g : Form65)

noncomputable def Form65.eval {F : Type} [Field F] (ρ : ℕ → F) : Form65 → F :=
  @Form65.rec (fun _ => F) (fun z => (z:F)) ρ (fun _ _ x y => x+y) (fun _ _ x y => x*y)

noncomputable def lift65 {F : Type} [Field F] (σ : ℕ → F) (q : F) (Y : Fin 13 → F) (i : ℕ) : F :=
  if i = 0 then q else if i = 34 then Y 12 else
  if h : 17 ≤ i ∧ i < 29 then Y ⟨i-17, by omega⟩ else σ i

noncomputable def pointForm65 (i : ℕ) : Form65 :=
  if i = 0 ∨ i = 17 then .lit 1 else
  if i = 1 ∨ i = 23 then .lit 0 else
  if i = 18 then .lit (1) else
  if i = 24 then .mul (.lit (1)) (.atom 0) else
  if i = 19 then .lit (-1) else
  if i = 25 then .mul (.lit (-6)) (.atom 0) else
  if i = 20 then .lit (5) else
  if i = 26 then .mul (.lit (26)) (.atom 0) else
  if i = 21 then .lit (-11) else
  if i = 27 then .mul (.lit (-60)) (.atom 0) else
  if i = 22 then .lit (-11) else
  if i = 28 then .mul (.lit (-476)) (.atom 0) else
  if i = 34 then .lit (491) else
  if i = 35 then .mul (.lit (9576)) (.atom 0) else
  .atom i

noncomputable def speedForm65 (i : ℕ) : Form65 :=
  if i = 18 then .mul (.lit 8) (.atom 17) else
  if i = 24 then .mul (.atom 0) (.atom 18) else
  if i = 19 then .mul (.lit 8) (.atom 19) else
  if i = 25 then .mul (.atom 0) (.atom 20) else
  if i = 20 then .mul (.lit 8) (.atom 21) else
  if i = 26 then .mul (.atom 0) (.atom 22) else
  if i = 21 then .mul (.lit 8) (.atom 23) else
  if i = 27 then .mul (.atom 0) (.atom 24) else
  if i = 22 then .mul (.lit 8) (.atom 25) else
  if i = 28 then .mul (.atom 0) (.atom 26) else
  if i = 34 then .mul (.lit 8) (.atom 27) else
  if i = 35 then .mul (.atom 0) (.atom 28) else
  .lit 0

noncomputable def epsForm65 : Form65 := .mul (.atom 0) (.atom 34)

end QSR.Integration.Ord.AxisField.Fast
