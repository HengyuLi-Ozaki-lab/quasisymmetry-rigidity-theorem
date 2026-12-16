import RowThree0bc
import Pull0bc
import SweepAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

theorem checkThree : check rowThree 12 2 (shiftedH 3)=true := by decide +kernel

theorem physicalThree (r : Remaining) (rows : FieldRows h r) :
    pval (pull (symbolW0q h r)) rowThree=0 :=
  transfer (basis_ne h r) (correctShift r rows 3) checkThree

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
