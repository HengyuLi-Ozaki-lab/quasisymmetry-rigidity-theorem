import Assembly44

/-! A change of generators in a two-dimensional extension. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
variable {R E F : Type} [Field R] [Field E] [Field F] [Algebra R F]

theorem join_pair [Algebra R E] [Algebra E F] [IsScalarTower R E F]
    {x y : F} (xt : Transcendental R x) (yt : Transcendental E y)
    (xe : x ∈ Set.range (algebraMap E F)) : AlgebraicIndependent R ![x,y] := by
  have hx := algebraicIndependent_iff_transcendental.mpr xt
  have hy := algebraicIndependent_iff_transcendental.mpr yt
  have sub : Set.range ![x] ⊆ Set.range (algebraMap E F) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    exact xe
  let g : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inr 0,Sum.inl 0]
  have ig : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g]
  have he : Sum.elim ![y] ![x] ∘ g = ![x,y] := by
    ext i
    fin_cases i <;> rfl
  rw [← he]
  exact (hx.sumElim_of_tower sub hy).comp g ig

theorem independent_second {x y : F} (h : AlgebraicIndependent R ![x,y]) :
    Transcendental (IntermediateField.adjoin R ({x} : Set F)) y := by
  have ht := h.transcendental_adjoin (s := ({0} : Set (Fin 2))) (i := 1) (by decide)
  have ti : Transcendental (Algebra.adjoin R ({x} : Set F)) y := by
    rw [Set.image_singleton] at ht
    exact ht
  exact ti.extendScalars _

theorem algebraic_preimage_over (R : Type) [Field R] [Algebra R F] (S : Set F) :
    let L := IntermediateField.adjoin R S
    Algebra.IsAlgebraic (Algebra.adjoin R (L.val ⁻¹' S)) L := by
  let L := IntermediateField.adjoin R S
  let T : Set L := L.val ⁻¹' S
  let A := Algebra.adjoin R T
  have contained (x : L) (hx : x ∈ A) : IsAlgebraic A x :=
    isAlgebraic_algebraMap (A:=L) (⟨x,hx⟩ : A)
  haveI : Algebra.IsAlgebraic A L := by
    constructor
    rintro ⟨x,hx⟩
    refine IntermediateField.adjoin_induction R
      (p:=fun z hz => IsAlgebraic A (⟨z,hz⟩ : L)) ?_ ?_ ?_ ?_ ?_ hx
    · intro u hu
      apply contained
      exact Algebra.subset_adjoin (s:=T) hu
    · intro c
      exact contained _ (A.algebraMap_mem c)
    · exact fun _ _ _ _ ha hb => ha.add hb
    · exact fun _ _ ha => ha.inv
    · exact fun _ _ _ _ ha hb => ha.mul hb
  exact this

theorem replace_pair {u v : Fin 2 → F} (h : AlgebraicIndependent R u)
    (le : ∀ i, u i ∈ IntermediateField.adjoin R (Set.range v)) : AlgebraicIndependent R v := by
  let L := IntermediateField.adjoin R (Set.range v)
  let x : Fin 2 → L := fun i => ⟨u i,le i⟩
  let y : Fin 2 → L := fun i =>
    ⟨v i,IntermediateField.subset_adjoin R _ (Set.mem_range_self i)⟩
  have ex : L.val ∘ x = u := funext fun _ => rfl
  have ey : L.val ∘ y = v := funext fun _ => rfl
  have eq : Set.range y = L.val ⁻¹' Set.range v := by
    ext z
    exact ⟨fun ⟨i,hi⟩ => ⟨i,congrArg L.val hi⟩,
      fun ⟨i,hi⟩ => ⟨i,Subtype.ext hi⟩⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin R (Set.range y)) L := by
    rw [eq]
    exact algebraic_preimage_over R _
  have hi : AlgebraicIndependent R (L.val ∘ x) := ex.symm ▸ h
  have lo := (hi.of_comp L.val).cardinalMk_le_trdeg
  have b := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite R y lo).1
  exact ey ▸ b.map' L.val.injective

end QSR.Integration.Ord.AxisField.Fiber
