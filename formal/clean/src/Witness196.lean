import Witness195
import Final0bc
import FinalUb
import FinalTT
import End0Ua
import End1Ua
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

open SlowUa Taylor0av

def Signs196 (m : Mark Ω B ψ) (r : Remaining) : Prop :=
  ∃ H J : ℝ, CommonTT.Labels (consts m r) X0 H L0 (D0 H J) (M0 J) (N0 H J) ∨
    CommonTT.Labels (consts m r) X1 H L1 (D1 H J) (M1 J) (N1 H J)

def Local196 (m : Mark Ω B ψ) (r : Remaining) : Prop :=
  Signs196 m r ∧ ∃ (O : ValuationSubring K) (co : ConstantsIn O), ∃ w x t,
    Slow0bc.Enhanced (labels m r co) w x t

theorem Data179.measure196 (d : Data179 h p r) (a : Site195 h r) : Local196 m r := by
  obtain ⟨_,l,c,O,co,ik,_,ix,it,g,e⟩ := a
  have pr := (d.bounded O co ik ix it).1
  refine ⟨?_,O,co,Slow0bc.start r d.rows co pr e⟩
  rcases c with ⟨x,y,t,b⟩|⟨x,y,t,b⟩
  · exact ⟨_,_,.inl (SlowUb.labels0 g l x y b)⟩
  exact ⟨_,_,.inr (SlowUb.labels1 g l x y b)⟩

theorem witness196 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Local196 m r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,q⟩ := witness195 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,z,d.measure196 q⟩
end QSR.Integration
