import Growth45

/-! A rational angular velocity closes the radial field even when
the radial velocity is transcendental. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F}
    {k j : F} (f : Fiber d k j)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

theorem stable_radial (ds : d f.s ∈ layer d k j 2) (rat : f.m ∈ f.radialField) :
    generated d k j = f.radialField ∧ layer d k j 2 = f.radialField := by
  have second : layer d k j 2 ≤ f.radialField := by
    rw [f.second_eq]
    exact f.second_le.mpr ⟨f.s_radial, rat, f.first_eq ▸ f.first_radial⟩
  have stable : Stable d f.radialField := by
    intro z hz
    refine deriv_span (d:=d) (L:=f.radialField) (le_refl _) ?_ hz
    intro x hx
    rcases hx with rfl|prev
    · exact second ds
    · have inL : x ∈ layer d k j 1 := f.first_eq.symm ▸ IntermediateField.subset_adjoin ℂ _ prev
      exact second (deriv_layer d k j inL)
  have kj := pair_mem d k j (show 0 ≤ 1 by decide)
  exact ⟨le_antisymm (generated_le stable (f.first_radial kj.1) (f.first_radial kj.2))
    (f.radial_le_second.trans (layer_le d k j (fun i _ => seeds d k j i))),
    le_antisymm second f.radial_le_second⟩

end QSR.Integration.Ord.AxisField.Fiber
