import Assembly35

/-! A dependence among the four first-layer coordinates survives the
adjoining of the radial and angular derivatives, including when some
of the coordinates coincide. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
   (f : Fiber d k j)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 230000

noncomputable def second_tuple : Fin 6 → F := ![k,j,d k,d j,f.s,f.m]

theorem second_tuple_layer [CharZero F] : layer d k j 2 =
    IntermediateField.adjoin ℂ (Set.range f.second_tuple) := by
  have mm (i : Fin 6) : f.second_tuple i ∈
      IntermediateField.adjoin ℂ (Set.range f.second_tuple) :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  apply le_antisymm
  · rw [f.second_eq, f.second_le, ← f.first_eq, first_layer]
    refine ⟨mm 4,mm 5,IntermediateField.adjoin_le_iff.mpr ?_⟩
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact mm 0
    · exact mm 1
    · exact mm 2
    · exact mm 3
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨i,rfl⟩
    have prev := layers_mono d k j (show 1 ≤ 2 by decide)
    have a := pair_mem d k j (show 0 ≤ 1 by decide)
    have b := pair_mem d k j (le_refl 1)
    fin_cases i
    · exact prev a.1
    · exact prev a.2
    · exact prev b.1
    · exact prev b.2
    · exact f.sm_mem.1
    · exact f.sm_mem.2

include f in
theorem second_le_five [CharZero F] (dep : ¬ AlgebraicIndependent ℂ (first_tuple d k j)) :
    Algebra.trdeg ℂ (layer d k j 2) ≤ 5 := by
  rw [f.second_tuple_layer]
  have dependent : ¬ AlgebraicIndependent ℂ f.second_tuple := by
    intro ind
    let g : Fin 4 → Fin 6 := fun i => ⟨i.val, by omega⟩
    have inj : Function.Injective g := by
      intro x y e
      exact Fin.ext (congrArg (fun i : Fin 6 => i.val) e)
    have eq : f.second_tuple ∘ g = first_tuple d k j := by
      funext i
      fin_cases i <;> rfl
    apply dep
    rw [← eq]
    exact ind.comp g inj
  simpa only [Nat.cast_ofNat] using (degree_drop (n:=5) dependent)

end QSR.Integration.Ord.AxisField.Fiber
