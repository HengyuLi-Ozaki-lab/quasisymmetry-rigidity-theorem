import Witness183
import FinalTc
import ZeroTL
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

theorem Data173.common_zero (d : Data173 h p r) (b : Common178 h r) : r.p₂ 1=0 := by
  obtain ⟨O,co,out,iw,ix⟩ := b.1
  exact CommonTL.zero r d.rows d.ends co out iw ix

theorem Data173.all_fast (d : Data173 h p r) (b : Rapid182 h) :
    r.p₂ 1=0 ∧ FastTc.All h r := by
  obtain ⟨O,co,out,nt⟩ := b.2
  exact FastTc.uniform d.rows d.spec.1 d.locked b.1 co out nt

def Split184 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r ∧ r.p₂ 1=0) ∨
  (Rapid183 h r ∧ FastTc.All h r) ∨ Half182 h p

theorem witness184 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ Split184 h p r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness183 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,?_⟩
  rcases q with ⟨c,l⟩|a|s
  · exact .inl ⟨c,l,d.common_zero c⟩
  · exact .inr (.inl ⟨a,(d.all_fast a.1).2⟩)
  exact .inr (.inr s)

end QSR.Integration
