import Classify46

/-! Rational coordinates for the radial field at high speed.
Only the change of generators requires a nonzero derivative. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000

noncomputable def specialTuple {F : Type} [Field F] [Algebra ℂ F]
    (d : Derivation ℂ F F) (k j s : F) : Fin 5 → F := ![k,j,(d k)⁻¹,d j,s/(d k)^3]

theorem Fiber.special_radial {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
    {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j) (nz : d k ≠ 0) :
    f.radialField = IntermediateField.adjoin ℂ (Set.range (specialTuple d k j f.s)) := by
  let T := IntermediateField.adjoin ℂ (Set.range (specialTuple d k j f.s))
  have hT (i : Fin 5) : specialTuple d k j f.s i ∈ T :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have dk : d k ∈ T := inv_inv (d k) ▸ inv_mem (show (d k)⁻¹ ∈ T from hT 2)
  have sm : f.s ∈ T := by
    have m := mul_mem (show f.s / (d k)^3 ∈ T from hT 4) (pow_mem dk 3)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 3 nz)] at m
  apply le_antisymm
  · refine f.radial_le.mpr ⟨sm,layer_le d k j ?_⟩
    intro i hi
    interval_cases i
    · exact ⟨hT 0,hT 1⟩
    · exact ⟨dk,hT 3⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have p := pair_mem d k j (show 0 ≤ 1 by decide)
    have q := pair_mem d k j (le_refl 1)
    fin_cases i
    · exact f.first_radial p.1
    · exact f.first_radial p.2
    · exact inv_mem (f.first_radial q.1)
    · exact f.first_radial q.2
    · exact div_mem f.s_radial (pow_mem (f.first_radial q.1) 3)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem free_special (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) :
    δ (k h) ≠ 0 ∧ AlgebraicIndependent ℂ (specialTuple δ (k h) (j h) f.s) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have free : BaseIndependent h := by
    by_contra dep
    have bad := high.trans ((dependent_iff_three h r f rows mf).mp dep)
    norm_num at bad
  have nz : δ (k h) ≠ 0 := by
    have tr : Transcendental ℂ (δ (k h)) :=
      (show AlgebraicIndependent ℂ (first_tuple δ (k h) (j h)) from free).transcendental 2
    intro e
    rw [e] at tr
    exact tr isAlgebraic_zero
  have lo : 5 ≤ Algebra.trdeg ℂ f.radialField := by
    rcases measured_slope_cases h r f rows mf with pole|over
    · exact (pole_dimension h r f rows mf pole).2.1.ge
    · exact high.trans over.same.le
  rw [f.special_radial nz] at lo
  refine ⟨nz,independent_at (n:=4) ?_⟩
  simpa only [Nat.cast_ofNat] using lo

end QSR.Integration.Ord.AxisField
