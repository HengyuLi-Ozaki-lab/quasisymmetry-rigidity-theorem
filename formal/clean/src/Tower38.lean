import Assembly35

/-! A single algebraic angular acceleration makes the third layer
algebraic over the second. The count of six generators requires no
independence of the coordinate tuple. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open Cardinal
variable {F : Type*} [Field F] [Algebra ℂ F] [CharZero F]
    {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000

theorem third_algebraic (ds : d f.s ∈ layer d k j 2)
    (alg : IsAlgebraic (layer d k j 2) f.ell) :
    ∀ z ∈ layer d k j 3, IsAlgebraic (layer d k j 2) z := by
  let E := layer d k j 2
  have old {z : F} (hz : z ∈ E) : IsAlgebraic E z :=
    isAlgebraic_algebraMap (A:=F) (⟨z,hz⟩ : E)
  intro z hz
  rw [f.third_of_radial ds] at hz
  refine IntermediateField.adjoin_induction ℂ (p:=fun t _ => IsAlgebraic E t)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro t ht
    rcases ht with rfl|prev
    · exact alg
    · apply old
      unfold E
      rw [f.second_eq]
      exact IntermediateField.subset_adjoin ℂ _ prev
  · exact fun c => old (E.algebraMap_mem c)
  · exact fun _ _ _ _ ha hb => ha.add hb
  · exact fun _ _ ha => ha.inv
  · exact fun _ _ _ _ ha hb => ha.mul hb

theorem third_degree (ds : d f.s ∈ layer d k j 2)
    (alg : IsAlgebraic (layer d k j 2) f.ell) :
    Algebra.trdeg ℂ (layer d k j 3) = Algebra.trdeg ℂ (layer d k j 2) :=
  degree_same (layers_mono d k j (show 2 ≤ 3 by decide)) (f.third_algebraic ds alg)

include f in
theorem second_le_six : Algebra.trdeg ℂ (layer d k j 2) ≤ 6 := by
  rw [f.second_eq]
  apply (adjoin_bound _).trans
  have insert_step (a : F) (s : Set F) {n : Cardinal} (h : #s ≤ n) :
      #(insert a s : Set F) ≤ n + 1 := mk_insert_le.trans (add_le_add_right h _)
  have card := insert_step f.s _ (insert_step f.m _ (insert_step k _ (insert_step j _
    (insert_step f.N _ (mk_singleton f.z).le))))
  norm_num at card
  exact card

end QSR.Integration.Ord.AxisField.Fiber
