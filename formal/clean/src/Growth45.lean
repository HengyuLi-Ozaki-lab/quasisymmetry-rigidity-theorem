import Assembly44

/-! Strict growth as soon as a transcendental element enters a given layer. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Cardinal
variable {F : Type} [Field F] [Algebra ℂ F] {E M : IntermediateField ℂ F}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

theorem degree_step (le : E ≤ M) {x : F} (hm : x ∈ M) (tx : Transcendental E x) :
    Algebra.trdeg ℂ E + 1 ≤ Algebra.trdeg ℂ M := by
  letI : Algebra E M := (IntermediateField.inclusion le).toAlgebra
  haveI : IsScalarTower ℂ E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let v : M →ₐ[E] F := { M.val.toRingHom with commutes' := fun _ => rfl }
  have pm : 1 ≤ Algebra.trdeg E M := by
    apply one_le_iff_pos.mpr
    apply pos_of_ne_zero
    intro hz
    exact tx ((isAlgebraic_algHom_iff v v.injective).mpr
      ((trdeg_eq_zero_iff.mp hz).isAlgebraic (⟨x,hm⟩ : M)))
  rw [← trdeg_add_eq (A:=↥M) ℂ E]
  exact add_le_add le_rfl pm

theorem independent_at {n : ℕ} {w : Fin (n+1) → F}
    (lo : ((n+1:ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range w))) :
    AlgebraicIndependent ℂ w := by
  by_contra dep
  have bad := lo.trans (degree_drop dep)
  exact (Nat.not_succ_le_self n) (by exact_mod_cast bad)

end QSR.Integration.Ord.AxisField
