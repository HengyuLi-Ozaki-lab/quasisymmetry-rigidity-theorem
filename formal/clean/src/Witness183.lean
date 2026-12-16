import Witness182
import FinalFastTb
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


open FastGe

def Rapid183 (h : Ready u m) (r : Remaining) : Prop :=
  Rapid182 h ∧ r.p₂ 1=0 ∧
    (centerTb m r ∨ Bound0y.diff m r= -2 ∨ Bound0y.diff m r=59/64)

theorem Data173.velocity (d : Data173 h p r) {O : ValuationSubring K}
    (co : ConstantsIn O) (out : Third.k h∉O) (ix : X h∈O) (nt : torque h∉O) :
    r.p₂ 1=0 ∧ ∃ w x t, Equal0v.Stationary h r O co w x t ∧ t≠0 ∧
      recordTb m r (putConstant co) w x t :=
  FastGe.fast d.rows d.spec.1 co out ix nt

theorem Data173.rapid (d : Data173 h p r) (z : Rapid182 h) : Rapid183 h r := by
  obtain ⟨O,co,out,nt⟩ := z.2
  obtain ⟨q,_,_,_,_,_,c⟩ := d.velocity co out (z.1 O co out) nt
  refine ⟨z,q,?_⟩
  rcases c with c|c|c
  · exact .inl c.2.1
  · exact .inr (.inl c.2.2)
  exact .inr (.inr c.2.2)

def Split183 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ Rapid183 h r ∨ Half182 h p

theorem witness183 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ Split183 h p r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness182 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,q.imp_right (Or.imp_left d.rapid)⟩

end QSR.Integration
