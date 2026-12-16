import Witness193
import CloseTS
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 42000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {m : Mark Ω B ψ}
variable {h : Ready u m} {r : Remaining}
open FastGe Spectrum0x


theorem Data179.noThird (d : Data179 h p r) (e : Common178 h r) :
    Bound0y.tag m r≠ -169/2 := by
  obtain ⟨O,co,ik,iw,ix⟩ := e.1
  exact CommonTS.no_third r d.rows d.ends co ik iw ix

theorem witness194 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ (Common178 h r ∧ CommonTK.Labels m r ∧ Mixed193 h r) := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,c,l,q⟩ := witness193 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,z,c,l,q.resolve_left (d.noThird c)⟩

end QSR.Integration
