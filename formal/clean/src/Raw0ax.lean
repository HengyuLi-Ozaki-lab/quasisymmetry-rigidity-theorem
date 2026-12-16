import Atlas0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

open Scale0at
set_option linter.unusedSectionVars false

noncomputable def center (l v w t : ℕ→E) (ξ : E) (i : ℕ) : E :=
  if i=0 then w 0 else if i=1 then -2*v 2/3 else if i=2 then l 2 else
  if i=3 then l 4 else if i=4 then l 5 else if i=5 then ξ else
  if i=6 then l 9 else if i=7 then l 10 else if i=8 then l 11 else
  if i=9 then l 12 else if i=10 then l 14 else if i=11 then l 15 else
  if i=12 then l 16 else if i=13 then t 0 else if i=14 then t 2 else
  if i=15 then t 3 else if i<24 then v (i-13) else if i<31 then t (i-20)
  else w (i-30)

noncomputable def bcode : Term55 := .div (.mul (.neg (.lit 2)) (.pow (.atom 0) 2)) (.atom 2)

noncomputable def ccode (n : ℕ) : Term55 :=
  let half := Term55.div (.mul bcode (.atom 3)) (.lit 2)
  if n=2 then .atom 2 else
  if n=3 then bcode else
  if n=4 then .atom 3 else
  if n=5 then .atom 4 else
  if n=6 then .add (.div (.sub (.mul (.lit 5) (.atom 5)) (.lit 22)) (.lit 12)) half else
  if n=7 then .lit 0 else
  if n=8 then .div (.mul (.neg (.pow (.atom 2) 2)) (.add (.div (.sub (.atom 5) (.lit 11)) (.lit 3)) half)) (.mul (.lit 2) (.pow (.atom 0) 2)) else
  if n=9 then .atom 6 else
  if n=10 then .atom 7 else
  if n=11 then .atom 8 else
  if n=12 then .atom 9 else
  if n=13 then .add (.mul (.lit 3) (.atom 7)) (.mul (.div bcode (.atom 2)) (.atom 11)) else
  if n=14 then .atom 10 else
  if n=15 then .atom 11 else
  if n=16 then .atom 12 else .lit 0

noncomputable def rawV (d : Vec) (n : ℕ) : PackT.Data :=
  if n=0 then .lit 1 else if n=1 then Z else
  if n=2 then run d (.div (.mul (.neg (.lit 3)) (.atom 1)) (.lit 2)) else
  if n≤10 then d (n+13) else .bad

noncomputable def rawW (d : Vec) (n : ℕ) : PackT.Data :=
  if n=0 then d 0 else d (n+30)

noncomputable def rawT (d : Vec) (n : ℕ) : PackT.Data :=
  if n=0 then d 13 else if n=1 then Z else if n=2 then d 14 else
  if n=3 then d 15 else if n≤10 then d (n+20) else .bad

noncomputable def rawL (d : Vec) (n : ℕ) : PackT.Data := run d (ccode n)

noncomputable def readout (d : Vec) : ℕ→Vec :=
  atlas (rawL d) (rawV d) (rawW d) (rawT d)

noncomputable def useB (d : Vec) : Vec := shear (rawL d) (rawV d) (rawW d) (rawT d)
noncomputable def useR (d : Vec) : Vec := evaluate (readout d) (assemble rowRParts)
noncomputable def useH (d : Vec) : Vec := evaluate (readout d) (assemble rowHParts)
noncomputable def useJ (d : Vec) : Vec := evaluate (readout d) (assemble rowJParts)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
