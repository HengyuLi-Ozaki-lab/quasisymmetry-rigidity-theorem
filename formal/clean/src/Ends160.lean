import Assembly159
import Witness2z
import Final0t
import FinalAB
import CloseI
import All2aa

noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 170000

variable {Ω : Set V} {B u : Target.Field} {ψ : Scalar} {m : Mark Ω B ψ}

def CaseZero160 (h : Ready u m) (r : Remaining) : Prop :=
  Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
    Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
    Transcendental ℂ (EndW0r.mass h) ∧ Time0t.Barrier h r ∧
    PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
    ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
      GainsN1s h O ∧ EndpointW0r h r O

def CaseOne160 (h : Ready u m) (r : Remaining) : Prop :=
  Selected80 h 1 ∧ Transcendental ℂ (W h) ∧ CurvatureTwo h ∧ EndsW1o h ∧
    (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 →
      SmallAB.Tested h r O) ∧
    ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧
      SmallAB.Tested h r O


theorem old_zero160 {h : Ready u m} {r : Remaining} (v : CaseZero160 h r) :
    CaseZero159 h r := by
  obtain ⟨sel,per,d,e,ty,ex,other⟩ := v
  exact ⟨sel,per,d,e,ty,ex.weaken,other⟩

theorem old_one160 {h : Ready u m} {r : Remaining} (v : CaseOne160 h r) :
    CaseOne159 h r := by
  obtain ⟨sel,tw,cur,prev,all,O,base,st,b⟩ := v
  exact ⟨sel,tw,cur,prev,fun P f s => (all P f s).1,O,base,st,b.1⟩

end QSR.Integration
