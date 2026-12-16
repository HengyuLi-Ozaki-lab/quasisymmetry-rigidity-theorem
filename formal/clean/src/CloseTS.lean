import FinalTR
import Real0bb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CommonTS
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option maxHeartbeats 5000000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar}
variable {m : Mark Ω B Ψ} {h : Ready u m} {O : ValuationSubring K}

theorem no_third (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (ik : k h∉O) (iw : W h∉O) (ix : X h/k h∈O)
    (xi : Bound0y.tag m r= -169/2) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨σ,f⟩ := CommonBA.thirdFacts r rows ends co ik iw ix xi
  exact CommonTR.exclude f

end QSR.Integration.Ord.AxisField.Lower.CommonTS
