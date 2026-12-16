import Assembly134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

/-- Absorb one y per occurrence of the five indicated coordinates.
The unscaled coordinate 13 is retained exactly, with no integrality
or nonvanishing requirement imposed on it. -/
theorem split135 {O : ValuationSubring K} {σ : ℕ → K} {y : K}
    (mem : ∀ j, j < 12 ∨ 17 < j → σ j ∈ O)
    (jets : ∀ j, 14 ≤ j → j ≤ 17 → y * σ j ∈ O) (xy : y * σ 12 = 1) (i : ℕ) :
    ∃ r : K, r ∈ O ∧
      y ^ (digit i 12 + digit i 14 + digit i 15 + digit i 16 + digit i 17) *
        Pack.value σ i = σ 1 ^ digit i 1 * σ 9 ^ digit i 9 * σ 13 ^ digit i 13 * r := by
  let boost (n j : ℕ) := if n = j then y ^ digit i n else 1
  have one (n : ℕ) (hn : n < 36) :
      (∏ j ∈ Finset.range 36, boost n j) = y ^ digit i n := by
    rw [Finset.prod_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · exact if_pos rfl
    · intro j _ ne
      exact if_neg ne.symm
  let c (j : ℕ) := boost 12 j * boost 14 j * boost 15 j * boost 16 j * boost 17 j *
    σ j ^ digit i j
  have all : (∏ j ∈ Finset.range 36, c j) =
      y ^ (digit i 12 + digit i 14 + digit i 15 + digit i 16 + digit i 17) *
        Pack.value σ i := by
    simp only [c,Finset.prod_mul_distrib,pow_add,Pack.value]
    rw [one 12 (by decide),one 14 (by decide),one 15 (by decide),
      one 16 (by decide),one 17 (by decide)]
  have plain (j : ℕ) (hj : j < 12 ∨ 17 < j ∨ j = 13) : c j = σ j ^ digit i j := by
    simp only [c,boost,if_neg (show 12 ≠ j by omega),if_neg (show 14 ≠ j by omega),
      if_neg (show 15 ≠ j by omega),if_neg (show 16 ≠ j by omega),
      if_neg (show 17 ≠ j by omega),one_mul]
  let R := (((Finset.range 36).erase 1).erase 9).erase 13
  refine ⟨∏ j ∈ R, c j,?_,?_⟩
  · apply O.prod_mem
    intro j hj
    have ne : j ≠ 13 := (Finset.mem_erase.mp hj).1
    by_cases reg : j < 12 ∨ 17 < j
    · rw [plain j (by omega)]
      exact O.pow_mem (mem j reg) _
    by_cases eq : j = 12
    · subst j
      simpa [c,boost,← mul_pow,xy] using (O.one_mem : (1:K) ∈ O)
    have lo : 14 ≤ j := by omega
    have hi : j ≤ 17 := by omega
    have norm : c j = (y * σ j)^digit i j := by
      interval_cases j <;> simp [c,boost,mul_pow]
    rw [norm]
    exact O.pow_mem (jets j lo hi) _
  · have h1 : 1 ∈ Finset.range 36 := by decide
    have h9 : 9 ∈ (Finset.range 36).erase 1 := by decide
    have h13 : 13 ∈ ((Finset.range 36).erase 1).erase 9 := by decide
    rw [← all,← Finset.mul_prod_erase _ _ h1,← Finset.mul_prod_erase _ _ h9,
      ← Finset.mul_prod_erase _ _ h13,plain 1 (by decide),plain 9 (by decide),
      plain 13 (by decide)]
    simp only [R,mul_assoc]

end QSR.Integration.Ord.AxisField.Lower
