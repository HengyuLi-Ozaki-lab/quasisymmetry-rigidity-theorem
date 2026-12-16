import Shift0ac
import ShiftGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
theorem atWeak {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : EndW0r.mass h ∉ O) (ik : Reduces O (k h) 0) :
    ∃ ν i ι, Weak h O (-(W h)⁻¹) i ν ι := by
  obtain ⟨ν,w⟩ := weak gen rank r rows co out ik
  exact ⟨ν,write r rows w⟩

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
