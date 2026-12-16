import Witness186
import FinalGu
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

def Split187 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ (Rapid183 h r ∧ Unit186 h r)

theorem Data179.reduce187 (d : Data179 h p r) (z : r.p₂ 1=0) (s : Split186 h r) : Split187 h r := by
  rcases s with c|⟨a,b⟩
  · exact .inl c
  rcases b with g|⟨l,_,_,_,_,_,_,_,_,⟨u,v,f,e⟩,o⟩|⟨l,_,_,_,_,_,_,_,_,⟨u,v,f,e⟩,o⟩
  · exact .inr ⟨a,g⟩
  · exact (HarmonicGu.excludeTwo d.rows z o l.1 u v f e).elim
  exact (HarmonicGu.excludeSeven d.rows z o l.1 u v f e).elim

theorem witness187 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Split187 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,a⟩ := witness186 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,z,d.reduce187 z a⟩

end QSR.Integration
