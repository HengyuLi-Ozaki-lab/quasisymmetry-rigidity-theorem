import Share0v
import Cells68V
import Cells48V
import Cells37V

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

noncomputable def compact {F : Type} [Field F] (a b l p q r w x : F) : F :=
    -3*a^2*b^2*l*w + a^2*b^2*l*x + 3*a^2*b^2*q + 2*a^2*b*p*x +
    16*a^2*b*w - 12*a^2*b*x + 6*a*b^2*r*w - 4*a*b^2*r*x -
    3*a*b*l*w^3 + a*b*l*w^2*x + 15*a*b*q*w^2 - 6*a*b*q*w*x +
    12*a*p*w^3 - 4*a*p*w^2*x + 8*a*w^3 - 4*a*w^2*x -
    28*a*w*x^2 + 16*a*x^3 - 6*b*r*w^3 + 2*b*r*w^2*x

noncomputable def raw (i : ℕ) : PackT.Data :=
  if i=0 then CellsV.snap12912 else
  if i=5 then CellsV.snap13721 else
  if i=7 then CellsV.snap13393 else
  if i=8 then CellsV.snap13582 else
  if i=9 then SmallAB.sweep else cacheV i

theorem rawCorrect (r : Remaining) (rows : FieldRows h r) (i : ℕ) :
    PackT.Correct (symbolW0q h r) 0 (raw i) := by
  unfold raw
  have v := cached r rows i
  rw [←cacheV_correct] at v
  split_ifs with h0 h5 h7 h8 h9
  · subst i
    rw [←CellsV.valueF2V]
    exact v
  · subst i
    rw [←CellsV.valueX1V]
    exact v
  · subst i
    rw [←CellsV.valueY1V]
    exact v
  · subst i
    rw [←CellsV.valueY2V]
    exact v
  · exact SmallAB.sweep_correct r rows
  · exact cached r rows i
end QSR.Integration.Ord.AxisField.Lower.Fast0w
