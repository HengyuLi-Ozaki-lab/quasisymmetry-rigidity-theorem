import Pole67
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

/-- The independent pair survives at the very same controlled place. -/
theorem residue68 (curv : CurvatureThree h) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
        (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
         AlgebraicIndependent ℂ ![w,v]) := by
  obtain ⟨_,⟨O,base,_,small,free⟩,fin⟩ := curv
  let E := IntermediateField.adjoin ℂ (Set.range ![W h,U h])
  let co : ConstantsIn O := fun c => base _ (E.algebraMap_mem c)
  let a : Fin 2 → E := fun i => ⟨![W h,U h] i,
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have hi : AlgebraicIndependent ℂ a := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply free p
    change reduceBase base (MvPolynomial.aeval a p) = 0
    rw [hp,map_zero]
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let f : E →ₐ[ℂ] ResidueField O := { reduceBase base with commutes' := fun _ => rfl }
  refine ⟨O,co,f (a 0),f (a 1),small,?_,?_,physical_log67 h O base small fin,?_⟩
  · exact ⟨restrictBase base (a 0),rfl,rfl⟩
  · exact ⟨restrictBase base (a 1),rfl,rfl⟩
  · have eq : f ∘ a = ![f (a 0),f (a 1)] := by
      funext i
      fin_cases i <;> rfl
    exact eq ▸ hi.map' (f:=f) f.injective

end QSR.Integration.Ord.AxisField.Lower

