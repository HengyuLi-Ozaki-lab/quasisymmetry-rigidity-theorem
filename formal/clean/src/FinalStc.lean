import JointStc
import H2TD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 140000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}

theorem hessian (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (s : StrongEnd h O) :
    2*CommonTD.H2 m r=3*(tag m r)^2-60*tag m r+200+8*m.b*StrongRead.torsion m r*(tag m r-12) := by
  linear_combination (CommonTD.atStrong r rows ends co s)/15+(delay rows ends co s)/15
end QSR.Integration.Ord.AxisField.Lower.Delay
