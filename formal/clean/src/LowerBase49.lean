import Assembly48

/-! Low-dimensional places. The pole is chosen only after proving the required
transcendence. All subfields are subfields of the original fraction field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
variable {F : Type} [Field F] [Algebra ℂ F]

theorem configuration {d : Derivation ℂ F F} {x y : F}
    (big : 3 ≤ Algebra.trdeg ℂ (layer d x y 1)) :
    AlgebraicIndependent ℂ ![x,y] := by
  have aux {z : F} (e : layer d x y 1 = IntermediateField.adjoin ℂ (Set.range ![x,y,z])) :
      AlgebraicIndependent ℂ ![x,y] := by
    rw [e] at big
    have hi := independent_at (n:=2) (w:=![x,y,z]) (by simpa using big)
    let g : Fin 2 → Fin 3 := ![0,1]
    have ig : Function.Injective g := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [g]
    have eg : ![x,y,z] ∘ g = ![x,y] := by ext i; fin_cases i <;> rfl
    exact eg ▸ hi.comp g ig
  have a := pair_mem d x y (show 0 ≤ 1 by decide)
  have b := pair_mem d x y (le_refl 1)
  have easy (z : F) (hz : z ∈ layer d x y 1) :
      IntermediateField.adjoin ℂ (Set.range ![x,y,z]) ≤ layer d x y 1 := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact a.1
    · exact a.2
    · exact hz
  by_cases tx : Transcendental ℂ x
  · let E := IntermediateField.adjoin ℂ ({x} : Set F)
    by_cases ty : Transcendental E y
    · exact Fiber.join_pair tx ty ⟨⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)⟩,rfl⟩
    have ya : IsAlgebraic E y := not_not.mp ty
    let M := IntermediateField.adjoin ℂ (Set.range ![x,y,d x])
    have mem (i : Fin 3) : ![x,y,d x] i ∈ M := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
    have le : E ≤ M := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem 0))
    have dy := algebraic_derivative (d:=d) le
      (fun _ hv => Fiber.deriv_span le (by rintro t (rfl : t = x); exact mem 2) hv) (mem 1) ya
    apply aux (z:=d x)
    refine le_antisymm (layer_le d x y ?_) (easy _ b.1)
    intro i hi
    interval_cases i
    · exact ⟨mem 0,mem 1⟩
    · exact ⟨mem 2,dy⟩
  · have xa : IsAlgebraic ℂ x := not_not.mp tx
    let M := IntermediateField.adjoin ℂ (Set.range ![x,y,d y])
    have mem (i : Fin 3) : ![x,y,d y] i ∈ M := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
    have le : IntermediateField.adjoin ℂ (∅ : Set F) ≤ M :=
      IntermediateField.adjoin_le_iff.mpr (Set.empty_subset _)
    have dx := algebraic_derivative (d:=d) le (fun _ hv => Fiber.deriv_span le (by simp) hv)
      (mem 0) (xa.tower_top _)
    apply aux (z:=d y)
    refine le_antisymm (layer_le d x y ?_) (easy _ b.2)
    intro i hi
    interval_cases i
    · exact ⟨mem 0,mem 1⟩
    · exact ⟨dx,mem 2⟩

def FreePole (x : F) {ι : Type} (v : ι → F) : Prop :=
  let E := IntermediateField.adjoin ℂ (Set.range v)
  ∃ (O : ValuationSubring F) (base : ∀ z ∈ E, z ∈ O),
    x ∉ O ∧ Reduces O x⁻¹ 0 ∧
    let u : ι → E := fun i => ⟨v i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
    ∀ p : MvPolynomial ι ℂ, reduceBase base (MvPolynomial.aeval u p) = 0 → p = 0

theorem free_pole {ι : Type} {x : F} {v : ι → F}
    (hx : Transcendental (IntermediateField.adjoin ℂ (Set.range v)) x)
    (hi : AlgebraicIndependent ℂ v) : FreePole x v := by
  let E := IntermediateField.adjoin ℂ (Set.range v)
  obtain ⟨O,base,out⟩ := place_of_transcendental E hx
  obtain ⟨e,one,_,zero⟩ := pole_inverse out
  refine ⟨O,base,out,⟨e,eq_inv_of_mul_eq_one_left one,zero⟩,?_⟩
  let u : ι → E := fun i => ⟨v i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have hi' : AlgebraicIndependent ℂ (E.val ∘ u) := hi
  have hu : AlgebraicIndependent ℂ u := hi'.of_comp E.val
  intro _ p hp
  have z := (reduceBase base).injective (hp.trans (map_zero (reduceBase base)).symm)
  exact algebraicIndependent_iff.mp hu p z

def FiniteOver (M E : IntermediateField ℂ F) : Prop :=
  E ≤ M ∧ (∀ z ∈ M, IsAlgebraic E z) ∧
    ∃ W : IntermediateField E F, W.restrictScalars ℂ = M ∧ FiniteDimensional E W

theorem finite_base {M E : IntermediateField ℂ F} {n : ℕ} {g : Fin n → F}
    (gen : M = IntermediateField.adjoin ℂ (Set.range g))
    (le : E ≤ M) (rank : Algebra.trdeg ℂ M = Algebra.trdeg ℂ E)
    (small : Algebra.trdeg ℂ M ≤ 3) : FiniteOver M E := by
  have alg : ∀ z ∈ M, IsAlgebraic E z := by
    intro z hz
    by_contra tr
    have bad := degree_step le hz tr
    rw [← rank] at bad
    have cases := small_cases (c:=Algebra.trdeg ℂ M)
    have pos : 1 ≤ Algebra.trdeg ℂ M := le_trans (le_add_self) bad
    rcases cases pos small with c|c|c <;> rw [c] at bad <;> norm_num at bad
  let W := IntermediateField.adjoin E (Set.range g)
  have inside : Set.range g ⊆ (M : Set F) := by
    rw [gen]
    exact IntermediateField.subset_adjoin ℂ _
  have fin : FiniteDimensional E W :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => (alg _ (inside hx)).isIntegral)
  refine ⟨le,alg,W,?_,fin⟩
  apply le_antisymm
  · intro x hx
    change x ∈ W at hx
    refine IntermediateField.adjoin_induction E (p:=fun z _ => z ∈ M)
      (fun _ hy => inside hy) (fun c => le c.property)
      (fun _ _ _ _ ha hb => add_mem ha hb) (fun _ _ ha => inv_mem ha)
      (fun _ _ _ _ ha hb => mul_mem ha hb) hx
  · rw [gen]
    exact IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin E _)

end QSR.Integration.Ord.AxisField.Lower
