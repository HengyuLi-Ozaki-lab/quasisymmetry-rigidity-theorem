import Assembly64
/-! Normalize a polynomial relation by one of its nonzero terms of greatest
valuation norm. The choice only uses the valuation-ring dichotomy. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
variable {F : Type} [Field F]

theorem largest67 (O : ValuationSubring F) (x : ℕ → F) (s : Finset ℕ)
    (nz : ∃ i ∈ s, x i ≠ 0) :
    ∃ l ∈ s, x l ≠ 0 ∧ ∀ i ∈ s, x i / x l ∈ O := by
  induction s using Finset.induction_on with
  | empty => simp at nz
  | @insert i s _ ih =>
    by_cases old : ∃ j ∈ s, x j ≠ 0
    · obtain ⟨l,hl,nl,g⟩ := ih old
      by_cases h : x i / x l ∈ O
      · refine ⟨l,Finset.mem_insert_of_mem hl,nl,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact h
        · exact g j hj
      have ni : x i ≠ 0 := by
        intro eq
        apply h
        rw [eq,zero_div]
        exact O.zero_mem
      have inv := (O.mem_or_inv_mem (x i/x l)).resolve_left h
      rw [inv_div] at inv
      refine ⟨i,Finset.mem_insert_self _ _,ni,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [div_self ni]
        exact O.one_mem
      · have r := O.toSubring.mul_mem (g j hj) inv
        rwa [div_mul_div_cancel₀ nl] at r
    · obtain ⟨j,hj,nj⟩ := nz
      rcases Finset.mem_insert.mp hj with rfl|hj
      · refine ⟨j,Finset.mem_insert_self _ _,nj,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · rw [div_self nj]
          exact O.one_mem
        · have z : x k = 0 := Classical.byContradiction fun h => old ⟨k,hk,h⟩
          rw [z,zero_div]
          exact O.zero_mem
      · exact (old ⟨j,hj,nj⟩).elim

variable [Algebra ℂ F] {L : IntermediateField ℂ F}
open Polynomial

theorem terms67 {x : F} (nx : x ≠ 0) (ax : IsAlgebraic L x) :
    ∃ (s : Finset ℕ) (a : ℕ → F), (∀ i ∈ s, a i ∈ L) ∧
      (∃ i ∈ s, a i * x^i ≠ 0) ∧ ∑ i ∈ s, a i * x^i = 0 := by
  obtain ⟨p,hp,eq⟩ := ax
  refine ⟨Finset.range (p.natDegree + 1),fun i => algebraMap L F (p.coeff i),
    fun i _ => (p.coeff i).property,?_,?_⟩
  · refine ⟨p.natDegree,Finset.mem_range.mpr (Nat.lt_succ_self _),
      mul_ne_zero ?_ (pow_ne_zero _ nx)⟩
    exact (_root_.map_ne_zero (algebraMap L F)).mpr (leadingCoeff_ne_zero.mpr hp)
  · simpa only [aeval_eq_sum_range,Algebra.smul_def] using eq

end QSR.Integration.Ord.AxisField.Lower
