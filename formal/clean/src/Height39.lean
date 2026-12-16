import Dependent38

/-! Transcendence degree after adjoining just the radial derivative. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open Cardinal
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000

noncomputable def radialField : IntermediateField ℂ F :=
  IntermediateField.adjoin ℂ (insert f.s f.first)

theorem s_radial : f.s ∈ f.radialField :=
  IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)

variable [CharZero F]

theorem radial_le {L : IntermediateField ℂ F} :
    f.radialField ≤ L ↔ f.s ∈ L ∧ layer d k j 1 ≤ L := by
  rw [f.first_eq]
  simp only [radialField, IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
  rfl

theorem first_radial : layer d k j 1 ≤ f.radialField :=
  (f.radial_le.mp (le_refl _)).2

theorem radial_tuple : f.radialField =
    IntermediateField.adjoin ℂ (Set.range (Fin.cons f.s (first_tuple d k j) : Fin 5 → F)) := by
  apply le_antisymm
  · rw [f.radial_le, first_layer, Fin.range_cons]
    exact ⟨IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _),
      IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)⟩
  · rw [Fin.range_cons, IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
    have le := f.first_radial
    rw [first_layer, IntermediateField.adjoin_le_iff] at le
    exact ⟨f.s_radial, le⟩

theorem height_five : Algebra.trdeg ℂ f.radialField ≤ 5 := by
  rw [f.radial_tuple]
  have bound := (adjoin_bound _).trans (mk_range_le
    (f := (Fin.cons f.s (first_tuple d k j) : Fin 5 → F)))
  simpa only [mk_fin, Nat.cast_ofNat] using bound

theorem height_four (dep : ¬AlgebraicIndependent ℂ (first_tuple d k j)) :
    Algebra.trdeg ℂ f.radialField ≤ 4 := by
  rw [f.radial_tuple]
  have dependent : ¬AlgebraicIndependent ℂ
      (Fin.cons f.s (first_tuple d k j) : Fin 5 → F) := by
    intro ind
    exact dep (ind.comp Fin.succ (Fin.succ_injective 4))
  simpa only [Nat.cast_ofNat] using (degree_drop (n := 4) dependent)

end QSR.Integration.Ord.AxisField.Fiber
