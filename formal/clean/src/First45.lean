import FirstPair45

/-! Independence in differential coordinates. Two independent invariants of
the velocities force independent velocities. A dependence among positions
would give a dependence among the velocities by differentiating once. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 250000
variable {F : Type} [Field F] [Algebra ℂ F]
variable {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)

theorem free_velocity (nt : Transcendental (layer d k j 0) f.N)
    (zt : Transcendental (IntermediateField.adjoin ℂ ({k,j,f.N} : Set F)) f.z) :
    AlgebraicIndependent (layer d k j 0) ![d k,d j] := by
  let E := layer d k j 0
  let M := IntermediateField.adjoin ℂ ({k,j,f.N} : Set F)
  have hm : k ∈ M ∧ j ∈ M ∧ f.N ∈ M := by
    have t : IntermediateField.adjoin ℂ ({k,j,f.N} : Set F) ≤ M := le_rfl
    simpa [IntermediateField.adjoin_le_iff,Set.insert_subset_iff] using t
  have le : E ≤ M := by
    apply layer_le
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨hm.1,hm.2.1⟩
  letI : Algebra E M := (IntermediateField.inclusion le).toAlgebra
  haveI : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ind := join_pair (E:=M) nt zt ⟨⟨_,hm.2.2⟩,rfl⟩
  apply replace_pair ind
  let L := IntermediateField.adjoin E (Set.range ![d k,d j])
  have old {t : F} (ht : t ∈ E) : t ∈ L := L.algebraMap_mem ⟨_,ht⟩
  have lo : layer d k j 1 ≤ L.restrictScalars ℂ := by
    apply layer_le
    intro i hi
    interval_cases i
    · have z := pair_mem d k j (le_refl 0)
      exact ⟨old z.1,old z.2⟩
    · exact ⟨IntermediateField.subset_adjoin E _ ⟨0,rfl⟩,
             IntermediateField.subset_adjoin E _ ⟨1,rfl⟩⟩
  intro i
  fin_cases i
  · exact lo f.Nz_mem.1
  · exact lo f.Nz_mem.2

theorem free_position (dind : AlgebraicIndependent (layer d k j 0) ![d k,d j]) :
    AlgebraicIndependent ℂ ![k,j] := by
  let E := layer d k j 0
  have k0 : k ∈ E := (pair_mem d k j (le_refl 0)).1
  have j0 : j ∈ E := (pair_mem d k j (le_refl 0)).2
  have kt : Transcendental ℂ k := by
    intro hk
    have lo : IntermediateField.adjoin ℂ (∅ : Set F) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      exact Set.empty_subset _
    have dk := algebraic_derivative (d:=d) lo
      (fun _ hx => deriv_span lo (by simp) hx) k0 (hk.tower_top _)
    exact dind.transcendental 0 (isAlgebraic_algebraMap (A:=F) (⟨_,dk⟩ : E))
  let L := IntermediateField.adjoin E ({d k} : Set F)
  have jt : Transcendental (IntermediateField.adjoin ℂ ({k} : Set F)) j := by
    intro hj
    have old {t : F} (ht : t ∈ E) : t ∈ L := L.algebraMap_mem ⟨_,ht⟩
    have lo : IntermediateField.adjoin ℂ ({k} : Set F) ≤ L.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (old k0))
    have dk : d k ∈ L := IntermediateField.subset_adjoin E _ (Set.mem_singleton _)
    have dj := algebraic_derivative (d:=d) lo
      (fun _ hx => deriv_span lo (by rintro t (rfl : t = k); exact dk) hx)
      (old j0) hj
    exact independent_second dind (isAlgebraic_algebraMap (A:=F) (⟨_,dj⟩ : L))
  exact join_pair kt jt ⟨⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)⟩,rfl⟩

theorem free_first (nt : Transcendental (layer d k j 0) f.N)
    (zt : Transcendental (IntermediateField.adjoin ℂ ({k,j,f.N} : Set F)) f.z) :
    AlgebraicIndependent ℂ (first_tuple d k j) := by
  have h := f.free_velocity nt zt
  have base : Set.range ![k,j] ⊆ Set.range (algebraMap (layer d k j 0) F) := by
    rintro _ ⟨i,rfl⟩
    have z := pair_mem d k j (le_refl 0)
    fin_cases i
    · exact ⟨⟨_,z.1⟩,rfl⟩
    · exact ⟨⟨_,z.2⟩,rfl⟩
  let g : Fin 4 → Fin 2 ⊕ Fin 2 := ![Sum.inr 0,Sum.inr 1,Sum.inl 0,Sum.inl 1]
  have ig : Function.Injective g := by
    intro i l
    fin_cases i <;> fin_cases l <;> simp [g]
  have he : Sum.elim ![d k,d j] ![k,j] ∘ g = first_tuple d k j := by
    ext i
    fin_cases i <;> rfl
  rw [← he]
  exact ((free_position h).sumElim_of_tower base h).comp g ig

end QSR.Integration.Ord.AxisField.Fiber
