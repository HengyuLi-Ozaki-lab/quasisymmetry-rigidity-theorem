import ProjectGc
import Cells68V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

noncomputable def factorF : Term55 := .mul (.lit 36) (.pow (.atom 2) 3)
noncomputable def factorR : Term55 :=
  .mul (.mul (.lit 102) (.pow (.atom 2) 2)) (.mul (.pow (.atom 0) 4) (.pow (.atom 41) 5))
noncomputable def factorH : Term55 :=
  .mul (.mul (.lit 372) (.pow (.atom 2) 2)) (.mul (.pow (.atom 0) 2) (.pow (.atom 41) 3))
noncomputable def conflict : PackT.Data :=
  ((runCode factorF).mul CellsV.snap12912).plus
    (((runCode factorR).mul (cacheV 4)).plus ((runCode factorH).mul (shiftedH 3)))

theorem conflict_ok (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 conflict := by
  have f := cached r rows 0
  have v : runCode (equationsT1 0) = CellsV.snap12912 := CellsV.valueF2V
  rw [←cacheV_correct,v] at f
  have ef := (runCode_spec h r factorF).mul f
  have er := (runCode_spec h r factorR).mul (cached r rows 4)
  have eh := (runCode_spec h r factorH).mul (correctShift r rows 3)
  simp only [mul_zero] at ef er eh
  have c := ef.plus (er.plus eh)
  rw [add_zero,add_zero] at c
  exact c

end QSR.Integration.Ord.AxisField.Lower.ShearGc
