import System78
import Limit77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def FastLimit78 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η ∧ Swift78 h O co η v) ∧
    (∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), z ∈ O) ∧
    η / (k h)⁻¹^2 ∈ O ∧ X h ≠ 0 ∧ (k h)^2/X h ∈ O ∧
    ∃ y : ResidueField O, y ≠ 0 ∧ Reduces O (η*δ (U h)) y

theorem measured_fast78 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : FastLimit78 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,bd,nx,b,y,ny,hy⟩ :=
    measured_growth77 h r rows f mf rank
  exact ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,
    fun sm => ⟨fast sm,swift78 h r rows co st g hw hu nx b (fast sm)⟩,base,bd,nx,b,y,ny,hy⟩

end QSR.Integration.Ord.AxisField.Lower
