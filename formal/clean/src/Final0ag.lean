import Physical0ag
import Solve0ag
import AtR0ag
import AtH0ag
import AtG0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Cone0ag
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac EndW0r Time0t
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e V Z : K} {ν : ℚ}

variable {f y : ResidueField O}
theorem Flow.roots (g : Flow h O f y) (r : Remaining) (rows : FieldRows h r) :
    y^2+putConstant g.co (m.a:ℂ)^2=0 ∨ (y-f)^2+putConstant g.co (m.a:ℂ)^2=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have na : putConstant g.co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have fr := g.physical r
  refine alternatives _ _ _ na (atR r rows fr) ?_ ?_
  · simpa only [neg_add,sub_eq_add_neg] using atH r rows fr
  · simpa only [neg_add,sub_eq_add_neg] using atG r rows fr

theorem incoming {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r)
    (co : ConstantsIn O) (ik : Reduces O (k h) 0) :
    ∃ f y, Flow h O f y ∧ (y^2+putConstant co (m.a:ℂ)^2=0 ∨
      (y-f)^2+putConstant co (m.a:ℂ)^2=0) := by
  obtain ⟨my,df⟩ := Small0af.finite_zero gen rank r rows co ik
  have v := of_regular gen rank co ik
    (Reduces.self (⟨_,df⟩:O)) (Reduces.self (⟨_,my⟩:O))
  exact ⟨_,_,v,v.roots r rows⟩

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
