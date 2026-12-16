import Exclude76
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Moving76 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η) ∧
    (∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), z ∈ O) ∧
    η / (k h)⁻¹^2 ∈ O ∧ ∃ y : ResidueField O, y ≠ 0 ∧ Reduces O (η*δ (U h)) y

theorem measured_moving76 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Moving76 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,b,hb,fix⟩ :=
    measured_restricted75 h r rows f mf rank
  have a : ∃ y : ResidueField O, Reduces O (η*δ (U h)) y :=
    ⟨_,Reduces.self (⟨_,g.du⟩ : O)⟩
  obtain ⟨y,ry⟩ := a
  refine ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,as_member hb,y,?_,ry⟩
  rintro rfl
  exact exclude76 h r rows co st hw hu g hb (fix ry)

end QSR.Integration.Ord.AxisField.Lower
