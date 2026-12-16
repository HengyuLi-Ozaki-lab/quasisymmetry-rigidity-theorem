import LowerBase49

/-! The last independent coordinate can always be sent to infinity, with
the entire coefficient field embedded in the residue field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
variable {F : Type} [Field F] [Algebra ℂ F] {M E : IntermediateField ℂ F}
  {n : ℕ} {v : Fin n → F} {x : F}

theorem adjoin_step (le : E ≤ M) (hx : x ∈ M)
    (recov : ∀ N : IntermediateField ℂ F, E ≤ N → x ∈ N → M ≤ N)
    (alg : IsAlgebraic E x) : Algebra.trdeg ℂ M = Algebra.trdeg ℂ E := by
  let L := IntermediateField.adjoin E ({x} : Set F)
  have lo : M ≤ L.restrictScalars ℂ :=
    recov _ (fun z h => L.algebraMap_mem ⟨z,h⟩)
      (IntermediateField.subset_adjoin E _ (Set.mem_singleton _))
  apply degree_same le
  intro z hz
  have zm : z ∈ L := lo hz
  refine IntermediateField.adjoin_induction E (p:=fun t _ => IsAlgebraic E t)
    ?_ ?_ ?_ ?_ ?_ zm
  · rintro _ (rfl : _ = x)
    exact alg
  · exact fun c => isAlgebraic_algebraMap (A:=F) c
  · exact fun _ _ _ _ ha hb => ha.add hb
  · exact fun _ _ ha => ha.inv
  · exact fun _ _ _ _ ha hb => ha.mul hb

theorem pole_from_tuple (hi : AlgebraicIndependent ℂ (Fin.cons x v : Fin (n+1) → F)) :
    FreePole x v := by
  have lo := hi.comp Fin.succ (Fin.succ_injective n)
  have sv : (Fin.cons x v : Fin (n+1) → F) ∘ Fin.succ = v := by
    ext i
    exact Fin.cons_succ _ _ _
  rw [sv] at lo
  refine free_pole ?_ lo
  let E := IntermediateField.adjoin ℂ (Set.range v)
  let N := IntermediateField.adjoin ℂ (Set.range (Fin.cons x v : Fin (n+1) → F))
  have eq : N = IntermediateField.adjoin ℂ (insert x (Set.range v)) := by
    rw [show N = IntermediateField.adjoin ℂ (Set.range (Fin.cons x v : Fin (n+1) → F)) from rfl,
      Fin.range_cons]
  have le : E ≤ N := eq.symm ▸ IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  have m : x ∈ N := by
    rw [eq]
    exact IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
  intro alg
  have t := adjoin_step le m (by
    intro L ha hb
    rw [eq,IntermediateField.adjoin_le_iff,Set.insert_subset_iff]
    exact ⟨hb,IntermediateField.adjoin_le_iff.mp ha⟩) alg
  have a : Algebra.trdeg ℂ N = ↑(n+1) := degree_equal hi
  have b : Algebra.trdeg ℂ E = ↑n := degree_equal lo
  rw [a,b] at t
  exact Nat.succ_ne_self n (by exact_mod_cast t)

theorem drop_third {a b c : F} (hi : AlgebraicIndependent ℂ ![a,b])
    (dep : ¬AlgebraicIndependent ℂ ![a,b,c]) :
    IsAlgebraic (IntermediateField.adjoin ℂ (Set.range ![a,b])) c := by
  let J := IntermediateField.adjoin ℂ (Set.range ![a,b])
  let N := IntermediateField.adjoin ℂ (Set.range ![a,b,c])
  have mem (i : Fin 3) : ![a,b,c] i ∈ N :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have le : J ≤ N := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact mem 0
    · exact mem 1
  by_contra tr
  have endp := (degree_step le (show c ∈ N from mem 2) tr).trans (degree_drop (n:=2) dep)
  have eq : Algebra.trdeg ℂ J = ↑(2:ℕ) := degree_equal hi
  rw [eq] at endp
  norm_num at endp

theorem add_third {a b c : F} (hi : AlgebraicIndependent ℂ ![a,b])
    (tr : Transcendental (IntermediateField.adjoin ℂ (Set.range ![a,b])) c) :
    AlgebraicIndependent ℂ ![a,b,c] := by
  by_contra dep
  exact tr (drop_third hi dep)

end QSR.Integration.Ord.AxisField.Lower
