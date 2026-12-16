import PinClosure
import Orbit
import OrdR
import MovingForms
import Transfer
import ShiftLaws

/-! A3 forward path. The scalar expansion of the first row is used here.
The differential expansion and the second row remain explicit obligations. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Slice Set

namespace Ord

def ScalarRep (model : Model) : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r →
    (∃ s, Pivot.Ordinary m s) →
    let A := model m.a m.b m.lam r
    A.a = m.a ∧ A.b = m.b ∧
    (∀ s : m.interval, Pivot.Ordinary m s.val →
      A.rowR (jet m s.val) = scalarExpression (m.params r) s) ∧
    ∀ s, Pivot.Ordinary m s → A.rowH (jet m s) (top m s) = H m r s

theorem represents_of_scalar {model : Model} (h : ScalarRep model) : Represents model := by
  intro O F P f v ho he hq m r ready sec ord
  obtain ⟨a,b,r₁,r₂⟩ := h O F P f v ho he hq m r ready sec ord
  refine ⟨a,b,?_,r₂⟩
  intro s hs
  have mem : s ∈ m.interval := by simp [Mark.interval,ready.full]
  exact (r₁ ⟨s,mem⟩ hs).trans (actual_R m r ⟨s,mem⟩).symm

end Ord

theorem conjectureA_of_forms {model : Ord.Model} (lift : FormsLift)
    (rows : Ord.ScalarRep model) (closed : Ord.NoOrbit model)
    (eliminate : PinneyProjection) (collar : SliceInput) : ConjectureA :=
  conjectureA_of_measured (measuredLift_of_forms lift)
    (Ord.exclude_of_model (Ord.represents_of_scalar rows) closed)
    (excludePinney_of_projection eliminate) (sourceInput_of_slices collar)

end QSR.Integration
