import Forms131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


noncomputable def slots131 (I g a b lam p₅ p₆ p₇ p₈ A d w x z v u f l : K) (j : ℕ) : K :=
  if j = 0 then I else
  if j = 1 then g else
  if j = 2 then a else
  if j = 3 then b else
  if j = 4 then lam else
  if j = 5 then p₅ else
  if j = 6 then p₆ else
  if j = 7 then p₇ else
  if j = 8 then p₈ else
  if j = 9 then A else
  if j = 10 then d else
  if j = 11 then w else
  if j = 12 then x else
  if j = 13 then z else
  if j = 14 then v else
  if j = 15 then u else
  if j = 16 then f else
  if j = 17 then l else
  0

end QSR.Integration.Ord.AxisField.Lower
