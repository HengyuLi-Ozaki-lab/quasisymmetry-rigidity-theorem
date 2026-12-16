import Final0w
import First1A
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

theorem actualSlope (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (mt : FaceZ.torque h∈O) :
    Required m r ∧ SmallAB.slope m r=1 ∧ Reduces O (X h-W h) 0 := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have mw : W h ∈ O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have sm : Reduces O (torque h/k h) 0 := by
    rw [div_eq_inv_mul]
    exact smulW1f st mt
  obtain ⟨p,q⟩ := SmallAB.lead r rows tw prev base st g sm
  let w : ResidueField O := residue O ⟨_,mw⟩
  have rw : Reduces O (W h) w := Reduces.self (⟨_,mw⟩ : O)
  have x := q.add ((co.specialize (SmallAB.slope m r)).mul rw)
  rw [sub_add_cancel,zero_add] at x
  have tr : Transcendental ℂ w := transN1r co tw base rw
  have eq := slopeOne r co p tr (Fast0w.compactRed r rows g co st mt rw x)
  refine ⟨p,eq,?_⟩
  rwa [eq,map_one,one_mul] at q

end QSR.Integration.Ord.AxisField.Lower.Bounded1
