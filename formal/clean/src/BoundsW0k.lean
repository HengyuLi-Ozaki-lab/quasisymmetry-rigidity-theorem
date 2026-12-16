import ReadHW0k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 340000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

noncomputable def BoundsW0k (h : Ready u m) : Prop :=
  ∀ (O : ValuationSubring K), ConstantsIn O → k h∉O → X h∉O →
    OrderW0k h O ∧ (V76 h/k h∈O ∨ V76 h/X h∈O) ∧
    Reduces O (U h/X h) 0 ∧ k h*(U h/X h)∈O ∧
    (X h/k h∈O → Reduces O (U h) 0 ∧ k h*U h∈O)

theorem boundsW0k (h : Ready u m) (r : Remaining) (rows : FieldRows h r)
    (ends : EndsW0j h) : BoundsW0k h := by
  intro O co out bad
  obtain ⟨_,R,g,_⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have bd : OrderW0k h O := by
    by_cases iw : W h∈O
    · have q : MovingW0j h O (X h)⁻¹ R := ⟨g,iw⟩
      exact fun _ ng mk mx => boundW0j r rows q ng mk mx
    by_contra fail
    obtain ⟨Y,fast⟩ := fastW0k r rows g iw fail
    exact stopFastW0k r rows fast
  exact ⟨bd,consequenceW0k g bd⟩

end QSR.Integration.Ord.AxisField.Lower
