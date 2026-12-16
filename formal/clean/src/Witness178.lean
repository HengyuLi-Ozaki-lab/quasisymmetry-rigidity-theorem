import Witness177
import FinalGk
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

theorem Data173.exclusive (d : Data173 h p r) {S O : ValuationSubring K}
    (cs : ConstantsIn S) (s : StrongEnd h S) (co : ConstantsIn O)
    (out : Third.k h∉O) : X h∉O := by
  intro ix
  have it := FastGh.bounded d.rows d.ends d.spec.1 co out ix cs s
  exact FastGk.conflict d.rows d.ends d.spec.1 co out ix it cs s

theorem Data173.noMixed (d : Data173 h p r) : ¬ Mixed175 h r := by
  rintro ⟨⟨S,O,cs,s,co,out,ix,_⟩,_⟩
  exact d.exclusive cs s co out ix

def Common178 (h : Ready u m) (r : Remaining) : Prop :=
  (∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ W h∉O ∧ X h/Third.k h∈O) ∧
  forceW0m m r=0

def Split178 (h : Ready u m) (r : Remaining) : Prop :=
  (Weak175 h r ∧ WeakLaw177 h r) ∨ Common178 h r ∨ AllTangent173 h ∨
    (TraceGa.AllStrong h ∧ TraceGa.Static h r ∧
     ((Extra177 h ∧ Bound0y.tag m r=74/19) ∨ Double177 h))

theorem Data177.split178 (d : Data177 h p r) (q : Split175 h r) : Split178 h r := by
  rcases q with w|c|t|m|⟨a,s,_⟩
  · exact .inl ⟨w,d.weakLaw w⟩
  · exact .inr (.inl c)
  · exact .inr (.inr (.inl t))
  · exact False.elim (d.noMixed m)
  exact .inr (.inr (.inr ⟨a,s,d.allStrongObstruction a⟩))

theorem witness178 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data177 h p r ∧ Split178 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness177 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,d.split178 q⟩
end QSR.Integration
