import Witness179
import FinalTJ
import FinalTK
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


theorem Data173.noWeak (d : Data173 h p r) : ¬∃ O, JointPoleW0l h O := by
  obtain ⟨P,e⟩ := d.system.exists
  exact CommonTJ.noWeak r d.rows d.ends d.modes e.closed d.rank.le

theorem Data173.joint (d : Data173 h p r) {O : ValuationSubring K} (co : ConstantsIn O)
    (ik : Third.k h∉O) (iw : W h∉O) : X h/Third.k h∈O :=
  Classical.byContradiction fun f => d.noWeak ⟨O,co,ik,iw,f⟩

theorem Data173.notWeak175 (d : Data173 h p r) : ¬Weak175 h r := by
  intro v
  obtain ⟨J,co,out⟩ := place_over_field ℂ d.tk
  exact d.noWeak ⟨J,(v.2.2 J co out).1⟩

theorem Data173.labels (d : Data173 h p r) (a : Common178 h r) :
    CommonTK.Labels m r := by
  obtain ⟨O,co,ik,iw,ix⟩ := a.1
  exact (CommonTK.labels r d.rows d.ends co ik iw ix).2

def Split180 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ AllTangent173 h ∨
    (TraceGa.AllStrong h ∧ TraceGa.Static h r ∧ Double177 h)

theorem witness180 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ Split180 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness179 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,?_⟩
  rcases q.resolve_left (fun v => d.notWeak175 v.1) with c|c
  · exact .inl ⟨c,d.labels c⟩
  exact .inr c

end QSR.Integration
