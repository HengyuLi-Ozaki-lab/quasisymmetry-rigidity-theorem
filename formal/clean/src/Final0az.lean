import Final0ay
import Use0az
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Bound0y Labels0au
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O P : ValuationSubring K}

theorem mixedPoles (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (strong : StrongEnd h O)
    (cp : ConstantsIn P) (ik : k h∉P) (iw : W h∉P) (ix : X h/k h∈P) :
    tag m r= -169/2 ∧ CommonTD.H2 m r= -13850455/28952 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨v,a,b,g⟩ := First0aw.start r rows ends co strong
  obtain ⟨w,d,t,y,z,s⟩ := finish g
  exact useSolved r rows ends co strong cp ik iw ix s

end QSR.Integration.Ord.AxisField.Lower.Series0ax
