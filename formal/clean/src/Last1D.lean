import Base1D
import FinalAC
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

open SmallAC

theorem regular (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (mt : torque h∈O) :
    ∃ T : ℂ, Matched h O r T := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have mw : W h ∈ O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have mf : δ (torque h)∈O := (g.2.2.2 _ (torsion_mem h) 1).1 mt
  have datum (z : K) (mz : z∈O) : ∃ v, Reduces O z v := ⟨_,Reduces.self (⟨_,mz⟩:O)⟩
  obtain ⟨w,rw⟩ := datum _ mw
  obtain ⟨t,rt⟩ := datum _ mt
  obtain ⟨f,rf⟩ := datum _ mf
  have tr : Transcendental ℂ w := transN1r co tw base rw
  have nw : w≠0 := by
    rintro rfl
    exact tr isAlgebraic_zero
  have nQ : w^2+putConstant co (cst m) ≠ 0 := by
    have e := notSecond tr (cst m) 1 (nc m)
    rw [map_one,one_mul,add_comm] at e
    exact e
  obtain ⟨req,sl,x⟩ := actualSlope r rows tw prev base st g mt
  have s : Solo m r := ⟨tags r req,sl⟩
  have bk : Good h O r := SmallAB.physical r g co mw st O.one_mem
    (by rw [mul_one,inv_mul_cancel₀ (show k h≠0 from inc_ne (curvature_nonzero h))])
    (by rw [pow_zero,one_mul,one_mul];exact mt)
  have dw := clock co prev base st rw
  have v := late rows s bk (early r co g rw dw x)
  have ry := correctionRead rows s bk v co rw rt rf nw
  have dy := corrected rows s bk v co rw rt rf ry
  have val (z : ℂ) : Pair74 h O 1 1 (putConstant co z) 0 := Pair74.cst co z
  obtain ⟨a,b,c,d,e⟩ := stop co g.2.2.1 (val _) (val _) (val _) (val _) (val _) (val _)
    (pair h (inW h) rw dw) (pair h (torsion_mem h) rt rf) (torquePair r co v rw rf)
    (pair h (inCorr h) ry dy) rfl nQ ((map_ne_zero _).mpr (nc m)) nw
  exact specialize r s co rw rt rf ry a b c d e

theorem actual (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (sel : Selected80 h 1) (fin : CurvatureTwo h)
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (sm : Reduces O (torque h/k h) 0) :
    ∃ T : ℂ, Matched h O r T :=
  regular r rows tw prev base st g (SmallAC.noSlow r rows tw sel fin prev base st g sm)

end QSR.Integration.Ord.AxisField.Lower.Bounded1
