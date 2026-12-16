import Height39

/-! An angular velocity algebraic over the radial field cannot have a
pole over that field. Its adjunction preserves transcendence degree. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

theorem finite_m (alg : IsAlgebraic f.radialField f.m)
    {O : ValuationSubring F} (EV : ∀ x ∈ f.radialField, x ∈ O) : f.m ∈ O := by
  letI : Algebra f.radialField O := (restrictBase EV).toAlgebra
  haveI : IsScalarTower f.radialField O F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have integral : IsIntegral O f.m := alg.isIntegral.tower_top
  have ints : O.valuation.Integers O :=
    ⟨Subtype.coe_injective,fun x => (O.valuation_le_one_iff _).mpr x.2,
      fun y hy => ⟨⟨y,(O.valuation_le_one_iff _).mp hy⟩,rfl⟩⟩
  exact (O.valuation_le_one_iff _).mp (ints.mem_of_integral integral)

variable [CharZero F]

theorem radial_le_second : f.radialField ≤ layer d k j 2 :=
  f.radial_le.mpr ⟨f.sm_mem.1,layers_mono d k j (show 1 ≤ 2 by decide)⟩

theorem over_radial (alg : IsAlgebraic f.radialField f.m) :
    Algebra.trdeg ℂ (layer d k j 2) = Algebra.trdeg ℂ f.radialField := by
  have old {z : F} (hz : z ∈ f.radialField) : IsAlgebraic f.radialField z :=
    isAlgebraic_algebraMap (A:=F) (⟨z,hz⟩ : f.radialField)
  apply degree_same f.radial_le_second
  intro z hz
  rw [f.second_eq] at hz
  refine IntermediateField.adjoin_induction ℂ (p:=fun t _ => IsAlgebraic f.radialField t)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases hx with rfl|rfl|prev
    · exact old f.s_radial
    · exact alg
    · apply old
      exact IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ prev)
  · exact fun c => old (f.radialField.algebraMap_mem c)
  · exact fun _ _ _ _ ha hb => ha.add hb
  · exact fun _ _ ha => ha.inv
  · exact fun _ _ _ _ ha hb => ha.mul hb

end QSR.Integration.Ord.AxisField.Fiber
