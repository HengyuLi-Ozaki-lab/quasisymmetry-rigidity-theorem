import MovingEndW0j
import PoleW0j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

noncomputable def EndsW0j (h : Ready u m) : Prop :=
  ∀ (O : ValuationSubring K) (co : ConstantsIn O), k h∉O →
  (X h∈O ∧ Reduces O (U h) 0 ∧ ∃ w : ResidueField O, Reduces O (W h) w ∧
    w^2 = -(putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ))) ∨
  (X h∉O ∧ ∃ R : ResidueField O, ClockW0j h O (X h)⁻¹ R ∧
    ((W h∈O ∧ ConeW0j h O) ∨
      (W h∉O ∧ Reduces O ((X h)⁻¹*W h) (-R) ∧
        Reduces O ((X h)⁻¹*δ (W h)/W h) R ∧ Reduces O (δ (W h)/(W h)^2) (-1) ∧
        Reduces O ((X h)⁻¹^2*U h) 0)))

theorem endsW0j (h : Ready u m) (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) : EndsW0j h := by
  intro O co out
  by_cases reg : X h∈O
  · exact .inl ⟨reg,(regularPoleW0 h r rows l2 f rank co out reg).2.2⟩
  obtain ⟨R,g⟩ := motionW0j h l2 f rank co out reg
  refine .inr ⟨reg,R,g,?_⟩
  by_cases iw : W h∈O
  · exact .inl ⟨iw,endMotionW0j (η:=(X h)⁻¹) (R:=R) r rows ⟨g,iw⟩⟩
  exact .inr ⟨iw,poleW0j r rows g iw⟩

end QSR.Integration.Ord.AxisField.Lower
