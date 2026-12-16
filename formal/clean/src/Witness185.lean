import Witness184
import FinalGr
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

theorem noHalf185 : ¬Half182 h p := by
  rintro ⟨_,q,C,_,_,meas,_,z,j,_,⟨g⟩⟩
  exact LiveSx.StepGp.UpperGr.impossible g meas z j

def Split185 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ (Rapid183 h r ∧ FastTc.All h r)

theorem witness185 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Split185 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness184 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,?_⟩
  rcases q with ⟨c,l,z⟩|a|s
  · exact ⟨z,.inl ⟨c,l⟩⟩
  · exact ⟨a.1.2.1,.inr a⟩
  exact (noHalf185 s).elim

end QSR.Integration
