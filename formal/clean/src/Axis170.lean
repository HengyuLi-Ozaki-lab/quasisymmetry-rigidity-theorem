import ActualBE
import ActualBJ
import SourceBK
import EntryBG
import Witness169

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack OriginAG OriginAS First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

theorem from169 (r : Remaining) (rows : FieldRows h r) (prev : Response169 h r) :
    ∃ (O : ValuationSubring K) (σ : ℕ → K), Tangent69 h O (X h)⁻¹ ∧
      ExactBH.Incoming h O (X h)⁻¹ σ := by
  obtain ⟨O,co,w,v,t,e,Q,E,g,st,hw,hu,hz,ind,f,null,s,d,pole,oc,cone,mz,hs,nw,⟨σ,a⟩,rest⟩ := prev
  letI : CharZero (ResidueField O) := co.characteristic
  have face := f.1.1
  have dq := f.2.1
  rcases rest with ⟨ha,hh,h0|h4⟩|inside
  · exact (ZeroBE.noZero r rows st g hw hu face dq d (iff_of_true pole rfl) rfl rfl rfl nw h0 ha hh).elim
  · exact (CornerBJ.impossible a rows st g oc.limits.chart hw hu face mz d.nonzero hs ha hh h4 nw).elim
  obtain ⟨refined,vel⟩ := interiorBG r rows st g hw hu face dq d (iff_of_true pole rfl) rfl rfl rfl nw inside
  exact ⟨O,liftJet h s σ,g,ExactBH.sourceBK a rows st g oc.limits.chart hw hu face mz d.nonzero hs
    inside refined vel nw⟩

end QSR.Integration.Ord.AxisField.Lower
