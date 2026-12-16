import Separate19

/-! Algebraicity of consecutive pairs implies equality of the
transcendence degrees. The ambient algebraic closure is never chosen. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
variable {F : Type*} [Field F] [Algebra ℂ F] {E M : IntermediateField ℂ F}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem degree_same (le : E ≤ M) (alg : ∀ z ∈ M, IsAlgebraic E z) :
    Algebra.trdeg ℂ M = Algebra.trdeg ℂ E := by
  letI : Algebra E M := (IntermediateField.inclusion le).toAlgebra
  haveI : IsScalarTower ℂ E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let v : M →ₐ[E] F := { M.val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsAlgebraic E M :=
    ⟨fun z => (isAlgebraic_algHom_iff v v.injective).mp (alg _ z.2)⟩
  rw [← trdeg_add_eq ℂ E,show Algebra.trdeg E M = 0 from trdeg_eq_zero,add_zero]

variable (d : Derivation ℂ F F) (x y : F)

theorem algebraic_layer {n : ℕ} (a : Acceleration d x y n) :
    ∀ z ∈ layer d x y (n+1), IsAlgebraic (layer d x y n) z := by
  let E := layer d x y n
  have old {z : F} (hz : z ∈ E) : IsAlgebraic E z :=
    isAlgebraic_algebraMap (A:=F) (⟨z,hz⟩ : E)
  intro z hz
  refine IntermediateField.adjoin_induction ℂ (p:=fun t _ => IsAlgebraic E t)
    ?_ ?_ ?_ ?_ ?_ hz
  · rintro w ⟨j,hj,hw⟩
    rcases hj.eq_or_lt with rfl | lt
    · rcases hw with rfl|rfl
      · exact a.1
      · exact a.2
    · have t := pair_mem d x y (Nat.le_of_lt_succ lt)
      rcases hw with rfl|rfl
      · exact old t.1
      · exact old t.2
  · exact fun c => old (E.algebraMap_mem c)
  · exact fun _ _ _ _ ha hb => ha.add hb
  · exact fun _ _ ha => ha.inv
  · exact fun _ _ _ _ ha hb => ha.mul hb

theorem degree_stabilizes {n : ℕ} (a : Acceleration d x y n) :
    Algebra.trdeg ℂ (generated d x y) = Algebra.trdeg ℂ (layer d x y n) := by
  rw [stabilizes d x y a]
  exact degree_same (layers_mono d x y (Nat.le_succ _)) (algebraic_layer d x y a)

end QSR.Integration.Ord.AxisField
