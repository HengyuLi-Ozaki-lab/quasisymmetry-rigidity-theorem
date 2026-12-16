import Witness194
import FinalHg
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


def Site195 (h : Ready u m) (r : Remaining) : Prop :=
  Common178 h r ∧ CommonTK.Labels m r ∧ Plain191 m r ∧
  ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ W h∈O ∧ X h∈O ∧ Slow193 h r O

theorem Data179.noQuick (d : Data179 h p r) {O : ValuationSubring K}
    (a : Plain191 m r) (q : Quick193 h r O) : False := by
  obtain ⟨_,_,w,x,t,s⟩ := q
  rcases a with ⟨l,m,_⟩|⟨l,m,_⟩
  · exact FastHg.exclude0 s d.rows l m
  exact FastHg.exclude1 s d.rows l m

theorem witness195 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Site195 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,c,l,a,O,co,ik,iw,ix,q⟩ := witness194 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,z,c,l,a,O,co,ik,iw,ix,q.resolve_right (d.noQuick a)⟩
end QSR.Integration
