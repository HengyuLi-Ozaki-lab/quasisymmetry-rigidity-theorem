import Project0ah
import AtG0ag
import SourceG10ae
import SourceR0ad
import SourceH0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}


theorem valueI (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 (runCode srcG1) := by
  have c := (runCode_spec h r facG1).mul (ShearGd.givenG1_correct r rows)
  have z := zero_spec ((runCode_spec h r srcG1).plus c.neg) (basis_ne h r) tstG1
  simp only [mul_zero,neg_zero,add_zero] at z
  rw [←z]
  exact runCode_spec h r srcG1

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
