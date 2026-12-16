import FiberFirst

/-! The differential of each finite layer lies in any field containing
that layer and the derivatives of a generating set. This applies to a
nonconstant denominator as a field element, even when it vanishes at
some real marks. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k h : F}

theorem deriv_span {T : Set F} {L : IntermediateField ℂ F}
    (lo : IntermediateField.adjoin ℂ T ≤ L) (src : ∀ t ∈ T, d t ∈ L)
    {z : F} (hz : z ∈ IntermediateField.adjoin ℂ T) : d z ∈ L := by
  refine IntermediateField.adjoin_induction ℂ (p:=fun t _ => d t ∈ L)
    src ?_ ?_ ?_ ?_ hz
  · intro c
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  · intro a b _ _ da db
    rw [Derivation.map_add]
    exact add_mem da db
  · intro a ha da
    by_cases e : a = 0
    · rw [e,inv_zero,Derivation.map_zero]
      exact zero_mem _
    rw [← one_div,deriv_div d _ _ e,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
    exact div_mem (neg_mem da) (pow_mem (lo ha) _)
  · intro a b ha hb da db
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem (lo ha) db) (mul_mem (lo hb) da)

theorem next_layer {n : ℕ} {T : Set F} {L : IntermediateField ℂ F}
    (eq : layer d k h n = IntermediateField.adjoin ℂ T)
    (lo : IntermediateField.adjoin ℂ T ≤ L) (src : ∀ t ∈ T, d t ∈ L) :
    layer d k h (n+1) ≤ L := by
  apply layer_le
  intro j hj
  rcases hj.eq_or_lt with rfl|lt
  · have a := pair_mem d k h (le_refl n)
    rw [eq] at a
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨deriv_span lo src a.1,deriv_span lo src a.2⟩
  · have a := pair_mem d k h (Nat.le_of_lt_succ lt)
    rw [eq] at a
    exact ⟨lo a.1,lo a.2⟩

variable (f : Fiber d k h)

theorem sm_mem : f.s ∈ layer d k h 2 ∧ f.m ∈ layer d k h 2 := by
  have z := f.Nz_mem.2
  exact ⟨deriv_layer d k h f.Nz_mem.1,
    div_mem (deriv_layer d k h z) ((layers_mono d k h (by decide : 1 ≤ 2)) z)⟩

theorem dz : d f.z = f.m * f.z := (div_mul_cancel₀ _ f.z_ne).symm

variable [CharZero F]

theorem second_eq : layer d k h 2 = IntermediateField.adjoin ℂ f.second := by
  have prev : IntermediateField.adjoin ℂ f.first ≤ layer d k h 2 := by
    rw [← f.first_eq]
    exact layers_mono d k h (by decide)
  have t := f.second_le.mp (le_refl _)
  have k1 := pair_mem d k h (show 1 ≤ 1 by decide)
  rw [f.first_eq] at k1
  have z1 := (f.first_le.mp t.2.2).2.2.2
  refine le_antisymm (next_layer f.first_eq t.2.2 ?_)
    (f.second_le.mpr ⟨f.sm_mem.1,f.sm_mem.2,prev⟩)
  intro x hx
  simp only [first,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact t.2.2 k1.1
  · exact t.2.2 k1.2
  · exact t.1
  · rw [f.dz]
    exact mul_mem t.2.1 z1

theorem third_of_radial (hs : d f.s ∈ layer d k h 2) :
    layer d k h 3 = IntermediateField.adjoin ℂ f.third := by
  have prev : IntermediateField.adjoin ℂ f.second ≤ layer d k h 3 := by
    rw [← f.second_eq]
    exact layers_mono d k h (by decide)
  have t := f.third_le.mp (le_refl _)
  rw [f.second_eq] at hs
  refine le_antisymm (next_layer f.second_eq t.2 ?_)
    (f.third_le.mpr ⟨deriv_layer d k h f.sm_mem.2,prev⟩)
  intro x hx
  simp only [second,Set.mem_insert_iff] at hx
  rcases hx with rfl|rfl|h1
  · exact t.2 hs
  · exact t.1
  · have z : x ∈ layer d k h 1 := by rw [f.first_eq]; exact IntermediateField.subset_adjoin ℂ _ h1
    have a := deriv_layer d k h z
    rw [show 1+1 = 2 by decide,f.second_eq] at a
    exact t.2 a

end QSR.Integration.Ord.AxisField.Fiber
