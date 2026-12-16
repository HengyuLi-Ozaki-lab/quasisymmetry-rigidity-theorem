import Witness191
import FinalFastTn
import FinalHc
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

open LinearTk

theorem Data179.noRate (d : Data179 h p r) (q : Rate191 h r) : False := by
  obtain ⟨s,n,θ,g,a⟩ := q
  apply n
  rcases a with ⟨e,y,t⟩|⟨b,hb,_⟩
  · unfold MassLaw at g
    rw [e] at g
    exact MotionHc.pair d s.pol t g
  obtain ⟨β,γ,h₁⟩ := s.joined d.tk hb g
  refine ⟨β,eta m r,γ,θ,h₁,?_⟩
  rw [map_one,mul_one]
  exact g

theorem witness192 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Bundle191 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,q⟩ := witness191 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,z,q.resolve_right d.noRate⟩
end QSR.Integration
