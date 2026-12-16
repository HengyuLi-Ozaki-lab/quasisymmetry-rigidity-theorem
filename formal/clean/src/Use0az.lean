import FinalHb
import FinalTP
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

theorem useSolved (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (strong : StrongEnd h O)
    (cp : ConstantsIn P) (ik : k h∉P) (iw : W h∉P) (ix : X h/k h∈P)
    {w d t y z : ResidueField O}
    (s : Solved (Taylor0av.labels m r co) (putConstant co (tag m r:ℂ)) w d t y z) :
    tag m r= -169/2 ∧ CommonTD.H2 m r= -13850455/28952 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  have pr := (physical_end r rows ends co strong.1 strong.2.1 strong.2.2).2.1.1
  rcases (CommonTK.labels r rows ends cp ik iw ix).2 with ⟨xi,p⟩|⟨xi,p⟩|ok
  · obtain ⟨e,g⟩ := CommonTP.read0 r rows ends cp ik iw ix xi
    exact (excludeA φ pr s xi p g).elim
  · obtain ⟨e,g⟩ := CommonTP.read1 r rows ends cp ik iw ix xi
    exact (excludeB φ pr s xi p g).elim
  · exact ok

end QSR.Integration.Ord.AxisField.Lower.Series0ax
