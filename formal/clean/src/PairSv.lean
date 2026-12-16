import HeadSv
import Raw0Sv
import Raw1Sv
import BaseGm
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SieveSv
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 550000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}
noncomputable def pair : ShearGd.Dual :=
  (ShearGd.Dual.eval ShearGm.pull raw0).plus (ShearGd.Dual.eval ShearGm.pull raw1).rotate

theorem raw0_ring : ShearGm.goodExpr raw0=true := by decide +kernel
theorem raw1_ring : ShearGm.goodExpr raw1=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.SieveSv
