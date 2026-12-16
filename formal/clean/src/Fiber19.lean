import Dependent19
import FiberDet

/-! It suffices to prove algebraicity of the two acceleration coordinates.
No condition on the angular acceleration or higher jets is imposed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
  (f : Fiber d k j)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

def AlgebraicPair : Prop :=
  IsAlgebraic (layer d k j 1) f.s ∧ IsAlgebraic (layer d k j 1) f.m

theorem acceleration_iff [CharZero F] : f.AlgebraicPair ↔ Acceleration d k j 1 := by
  let E := layer d k j 1
  constructor
  · intro h
    have old {z : F} (hz : z ∈ E) : IsAlgebraic E z :=
      isAlgebraic_algebraMap (A:=F) (⟨z,hz⟩ : E)
    have alg (z : F) (hz : z ∈ layer d k j 2) : IsAlgebraic E z := by
      rw [f.second_eq] at hz
      refine IntermediateField.adjoin_induction ℂ (p:=fun t _ => IsAlgebraic E t)
        ?_ ?_ ?_ ?_ ?_ hz
      · intro t ht
        rcases ht with rfl|rfl|prev
        · exact h.1
        · exact h.2
        · apply old
          unfold E
          rw [f.first_eq]
          exact IntermediateField.subset_adjoin ℂ _ prev
      · exact fun c => old (E.algebraMap_mem c)
      · exact fun _ _ _ _ ha hb => ha.add hb
      · exact fun _ _ ha => ha.inv
      · exact fun _ _ _ _ ha hb => ha.mul hb
    have mem := pair_mem d k j (le_refl 2)
    exact ⟨alg _ mem.1,alg _ mem.2⟩
  · intro h
    have a := algebraic_layer d k j h
    exact ⟨a _ f.sm_mem.1,a _ f.sm_mem.2⟩

theorem ell_algebraic [CharZero F] (a : f.AlgebraicPair) :
    f.ell ∈ layer d k j 2 ∧ IsAlgebraic (layer d k j 1) f.ell := by
  have alg := f.acceleration_iff.mp a
  have mem : f.ell ∈ layer d k j 2 :=
    algebraic_derivative (layers_mono d k j (show 1 ≤ 2 by decide))
      (fun _ hz => deriv_layer d k j hz) f.sm_mem.2 a.2
  exact ⟨mem,algebraic_layer d k j alg _ mem⟩

end QSR.Integration.Ord.AxisField.Fiber
