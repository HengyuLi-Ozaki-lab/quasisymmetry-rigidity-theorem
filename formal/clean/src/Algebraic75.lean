import Strict67

/-! A derivation that acts trivially on the base residue ring acts
trivially on all integral elements of an algebraic extension, provided
its logarithmic values are integral. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {L M : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ : F}

theorem integral_alg75 (con : ConstantsIn O) (le : L ≤ M)
    (alg : ∀ x ∈ M, IsAlgebraic L x)
    (base : ∀ x ∈ L, x ∈ O → Reduces O (μ * D x) 0)
    (all : ∀ x ∈ M, μ * D x / x ∈ O) :
    ∀ x ∈ M, x ∈ O → Reduces O (μ * D x) 0 := by
  intro x mx ox
  let u := residue O (⟨x,ox⟩ : O)
  have rx : Reduces O x u := Reduces.self (⟨x,ox⟩ : O)
  by_cases nu : u = 0
  · rw [nu] at rx
    exact small_der67 all mx rx
  have nx := rx.nonzero nu
  let w := residue O (⟨_,all x mx⟩ : O)
  have rw' : Reduces O (μ * D x / x) w := Reduces.self (⟨_,all x mx⟩ : O)
  by_cases nw : w = 0
  · have q := rw'.mul rx
    rw [div_mul_cancel₀ _ nx,nw,zero_mul] at q
    exact q
  obtain ⟨s,a,ma,ne,eq⟩ := terms67 nx (alg x mx)
  have ne' : ∃ i ∈ s, a i ≠ 0 := by
    obtain ⟨i,hi,h⟩ := ne
    exact ⟨i,hi,left_ne_zero_of_mul h⟩
  obtain ⟨l,ls,nl,top⟩ := largest67 O a s ne'
  let b (i : ℕ) := a i / a l
  let z (i : ℕ) := if p : i ∈ s then residue O (⟨b i,top i p⟩ : O) else 0
  let h (i : ℕ) := b i * x^i
  let v (i : ℕ) := z i * u^i
  have atz : ∀ i ∈ s, Reduces O (b i) (z i) := by
    intro i hi
    unfold z
    rw [dif_pos hi]
    exact Reduces.self (⟨b i,top i hi⟩ : O)
  have pow (i : ℕ) : μ * D (x^i) = (i:F) * (μ * D x / x) * x^i := by
    simpa only [one_mul,div_one,Derivation.map_one_eq_zero,mul_zero,zero_add,sub_zero]
      using divided_der67 D μ 1 x 1 nx one_ne_zero i
  have cert : ∀ i ∈ s, h i ∈ M ∧ Reduces O (h i) (v i) ∧
      Reduces O (μ * D (h i)) (((i:ResidueField O)*w - 0)*v i) := by
    intro i hi
    have mi : b i ∈ L := div_mem (ma i hi) (ma l ls)
    have atv : Reduces O (h i) (v i) := (atz i hi).mul (rx.pow i)
    refine ⟨mul_mem (le mi) (pow_mem mx i),atv,?_⟩
    have n : Reduces O (i:F) i := ⟨(i:O),map_natCast O.subtype _,map_natCast _ _⟩
    have q := ((base (b i) mi (top i hi)).mul (rx.pow i)).add ((n.mul rw').mul atv)
    rw [zero_mul,zero_add] at q
    rw [sub_zero]
    convert q using 1
    unfold h
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination b i * pow i
  have sm : Reduces O (∑ i ∈ s, h i) 0 := by
    dsimp only [h,b]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,eq,zero_div]
    exact Reduces.zero O
  have zero := eliminate67 con all w 0 nw s h v cert sm l ls
  have last := atz l ls
  change Reduces O (a l / a l) (z l) at last
  rw [div_self nl] at last
  have one := last.unique (Reduces.one O)
  unfold v at zero
  rw [one,one_mul] at zero
  exact (pow_ne_zero l nu zero).elim

end QSR.Integration.Ord.AxisField.Lower
