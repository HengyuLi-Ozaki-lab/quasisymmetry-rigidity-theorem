import Assembly133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

/-- Extract the three prescribed factors without any nonvanishing assumption.
When j = k the two unit exponents in the corresponding slot are both used. -/
theorem factor134 {O : ValuationSubring K} {σ : ℕ → K}
    (mem : ∀ j, σ j ∈ O) (i n j k : ℕ)
    (hj : j=12 ∨ j=13) (hk : k=1 ∨ k=9 ∨ k=12 ∨ k=13)
    (hg : n + (if k=1 then 1 else 0) ≤ digit i 1)
    (ha : (if k=9 then 1 else 0) ≤ digit i 9)
    (hx : (if j=12 then 1 else 0)+(if k=12 then 1 else 0) ≤ digit i 12)
    (hz : (if j=13 then 1 else 0)+(if k=13 then 1 else 0) ≤ digit i 13) :
    ∃ y : K, y ∈ O ∧ Pack.value σ i = σ 1 ^ n * σ j * σ k * y := by
  let d (l : ℕ) := (if 1=l then n else 0) + (if j=l then 1 else 0) +
    (if k=l then 1 else 0)
  have le (l : ℕ) : d l ≤ digit i l := by
    unfold d
    by_cases a : l=1
    · subst l
      simpa only [if_pos rfl, if_neg (show j ≠ 1 by omega), add_zero] using hg
    by_cases b : l=9
    · subst l
      simpa only [if_neg (show (1:ℕ) ≠ 9 by decide), if_neg (show j ≠ 9 by omega),
        zero_add] using ha
    by_cases c : l=12
    · subst l
      simpa only [if_neg (show (1:ℕ) ≠ 12 by decide), zero_add] using hx
    by_cases f : l=13
    · subst l
      simpa only [if_neg (show (1:ℕ) ≠ 13 by decide), zero_add] using hz
    rw [if_neg (Ne.symm a),if_neg (show j ≠ l by omega),if_neg (show k ≠ l by omega)]
    exact Nat.zero_le _
  let e (l : ℕ) := digit i l - d l
  have extract (p m : ℕ) (hp : p < 36) :
      (∏ l ∈ Finset.range 36, σ l ^ (if p=l then m else 0)) = σ p ^ m := by
    rw [Finset.prod_eq_single_of_mem p (Finset.mem_range.mpr hp)]
    · rw [if_pos rfl]
    · intro l _ ne
      rw [if_neg ne.symm,pow_zero]
  refine ⟨∏ l ∈ Finset.range 36, σ l ^ e l,?_,?_⟩
  · exact O.prod_mem (fun l _ => O.pow_mem (mem l) _)
  calc
    Pack.value σ i = ∏ l ∈ Finset.range 36, σ l ^ (d l + e l) := by
      apply Finset.prod_congr rfl
      intro l _
      rw [show d l + e l = digit i l from Nat.add_sub_of_le (le l)]
    _ = _ := by
      simp only [d,pow_add,Finset.prod_mul_distrib]
      rw [extract 1 n (by decide),extract j 1 (by omega),extract k 1 (by omega),pow_one,pow_one]

end QSR.Integration.Ord.AxisField.Lower
