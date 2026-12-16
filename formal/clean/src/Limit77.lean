import Limit76
import Exclude77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Growth77 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η) ∧
    (∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), z ∈ O) ∧
    η / (k h)⁻¹^2 ∈ O ∧ X h ≠ 0 ∧ (k h)^2/X h ∈ O ∧
    ∃ y : ResidueField O, y ≠ 0 ∧ Reduces O (η*δ (U h)) y

theorem measured_growth77 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Growth77 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,bd,y,ny,hy⟩ :=
    measured_moving76 h r rows f mf rank
  have ns := exclude77 h r rows co st g hw hu bd ny hy
  refine ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,bd,?_,?_,y,ny,hy⟩
  · intro z
    apply ns
    rw [z,mul_zero]
    exact Reduces.zero O
  · by_contra pole
    obtain ⟨a,one,_,zero⟩ := pole_inverse pole
    have i := eq_inv_of_mul_eq_one_left one
    rw [inv_div,div_eq_mul_inv,← inv_pow,mul_comm] at i
    exact ns ⟨a,i,zero⟩

end QSR.Integration.Ord.AxisField.Lower
