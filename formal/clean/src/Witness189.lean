import FinalFastTj
import Witness188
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

def Order189 (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → FractionTj.OrderTwo h O

theorem Data179.order189 (d : Data179 h p r) (z : r.p₂ 1=0)
    (g : Unit186 h r) : Order189 h := by
  intro O co out
  obtain ⟨w,t,s⟩ := g.2 O co out
  exact FractionTj.orderTwo s d.rows z

def Split189 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨
    (Rapid183 h r ∧ Unit186 h r ∧ Order189 h ∧ ¬Pair188 h r)

theorem witness189 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Split189 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,a⟩ := witness188 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,z,?_⟩
  rcases a with c|⟨q,g,n⟩
  · exact .inl c
  exact .inr ⟨q,g,d.order189 z g,n⟩

end QSR.Integration
