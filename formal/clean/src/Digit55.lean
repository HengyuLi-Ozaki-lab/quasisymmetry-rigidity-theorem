import Data55

/-! Derivative of one packed monomial. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Pack
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2700000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

noncomputable def active55 : List ℕ := [0,1,17,18,19,20,21,22,23,24,25,26,27,28]

noncomputable def successor55 (i : ℕ) : ℕ :=
  if i = 0 then 17 else if i = 1 then 23 else if i = 22 then 34 else
  if i = 28 then 35 else if 17 ≤ i ∧ i ≤ 27 then i+1 else 0

noncomputable def replace55 (n i : ℕ) : ℕ :=
  n - 65536^i + 65536^(successor55 i)

private theorem erase_digit {n i : ℕ} (ne : digit n i ≠ 0) (j : ℕ) :
    digit (n - 65536^i) j = if j = i then digit n j - 1 else digit n j := by
  unfold digit at ne ⊢
  have pos (k : ℕ) : 0 < 65536^k := Nat.pow_pos (by decide)
  have low : 65536^i ≤ n := by
    by_contra! h
    rw [Nat.div_eq_of_lt h,Nat.zero_mod] at ne
    exact ne rfl
  have hi := Nat.div_eq_sub_div (pos i) low
  rcases lt_trichotomy j i with less | equal | more
  · rw [if_neg less.ne]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i from less)
    have decomp : 65536^i = 65536^j * (65536 * 65536^k) := by
      rw [hk,pow_add,pow_succ,mul_assoc]
    have q : n / 65536^j = (n - 65536^i) / 65536^j + 65536 * 65536^k := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel low]
      rw [decomp,Nat.add_mul_div_left _ _ (pos j)]
    rw [q,Nat.add_mul_mod_self_left]
  · subst j
    rw [if_pos rfl]
    omega
  · rw [if_neg more.ne']
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from more)
    have q : (n - 65536^i) / 65536^i / 65536 = n / 65536^i / 65536 := by omega
    rw [hk,pow_add,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,q]

private theorem good_erase {b n i : ℕ} (a : Good b n)
    (ne : digit n i ≠ 0) : Good b (n - 65536^i) := by
  intro j hj
  have h := a j hj
  rw [erase_digit ne]
  split <;> omega

private theorem active_range (i : ℕ) (mem : i ∈ active55) :
    i < 36 ∧ successor55 i < 36 := by
  simp only [active55,List.mem_cons,List.not_mem_nil,or_false] at mem
  unfold successor55
  split_ifs <;> omega

theorem good_replace {b n i : ℕ} (a : Good b n) (lt : b+1 < 65536)
    (mem : i ∈ active55) (ne : digit n i ≠ 0) :
    Good (b+1) (replace55 n i) :=
  good_add (good_erase a ne) (good_atom _ (active_range i mem).2) lt

private theorem finite_deriv (S : Finset ℕ) (f : ℕ → K) :
    δ (∏ i ∈ S, f i) = ∑ i ∈ S, δ (f i) * ∏ j ∈ S.erase i, f j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      ih,Finset.mul_sum,Finset.sum_insert hi,Finset.erase_insert hi,add_comm,mul_comm _ (δ _)]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have ne : i ≠ j := by rintro rfl; contradiction
    have ni : i ∉ S.erase j := fun hm => hi (Finset.mem_of_mem_erase hm)
    rw [Finset.erase_insert_of_ne ne,Finset.prod_insert ni]
    ring

private theorem erase_value (σ : ℕ → K) {n i : ℕ} (hi : i < 36)
    (ne : digit n i ≠ 0) :
    value σ (n - 65536^i) =
      (∏ j ∈ (Finset.range 36).erase i, σ j ^ digit n j) * σ i ^ (digit n i - 1) := by
  unfold value
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hi)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    rw [erase_digit ne,if_neg (Finset.mem_erase.mp hj).1]
  · rw [erase_digit ne,if_pos rfl]

private theorem active_deriv {i : ℕ} (mem : i ∈ active55) :
    δ (symbol55 h r i) = symbol55 h r (successor55 i) := by
  simp only [active55,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem inactive_deriv {i : ℕ} (hi : i < 34) (mem : i ∉ active55) :
    δ (symbol55 h r i) = 0 := by
  interval_cases i
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact δ.map_algebraMap (m.a : ℂ)
  · exact δ.map_algebraMap (m.b : ℂ)
  · exact δ.map_algebraMap (m.lam : ℂ)
  · exact δ.map_algebraMap (r.K₀ : ℂ)
  · exact δ.map_algebraMap (r.p₂ 0 : ℂ)
  · exact δ.map_algebraMap (r.p₂ 1 : ℂ)
  · exact δ.map_algebraMap (r.p₂ 2 : ℂ)
  · exact δ.map_algebraMap (r.m₂ 0 : ℂ)
  · exact δ.map_algebraMap (r.m₂ 1 : ℂ)
  · exact δ.map_algebraMap (r.m₂ 2 : ℂ)
  · exact δ.map_algebraMap (r.f₃ 0 : ℂ)
  · exact δ.map_algebraMap (r.f₃ 1 : ℂ)
  · exact δ.map_algebraMap (r.f₃ 2 : ℂ)
  · exact δ.map_algebraMap (r.f₃ 3 : ℂ)
  · exact δ.map_algebraMap (r.n₂ : ℂ)
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact (mem (by decide)).elim
  · exact δ.map_algebraMap (r.C₂ : ℂ)
  · exact δ.map_algebraMap (r.m₃ 0 : ℂ)
  · exact δ.map_algebraMap (r.m₃ 1 : ℂ)
  · exact δ.map_algebraMap (r.m₃ 2 : ℂ)
  · exact δ.map_algebraMap (r.m₃ 3 : ℂ)

theorem value_deriv {b n : ℕ} (a : Good b n) (lt : b+1 < 65536)
    (u : digit n 34 = 0) (v : digit n 35 = 0) :
    δ (value (symbol55 h r) n) = (active55.map
      (fun i => (digit n i : K) * value (symbol55 h r) (replace55 n i))).sum := by
  let σ := symbol55 h r
  let S := Finset.range 36
  let f : ℕ → K := fun i => σ i ^ digit n i
  let g : ℕ → K := fun i => δ (f i) * ∏ j ∈ S.erase i, f j
  have sub : active55.toFinset ⊆ S := by
    intro i hi
    exact Finset.mem_range.mpr (active_range i (List.mem_toFinset.mp hi)).1
  have vanish : ∀ i ∈ S, i ∉ active55.toFinset → g i = 0 := by
    intro i hi mem
    have upper := Finset.mem_range.mp hi
    change _ < 36 at upper
    have zero : δ (f i) = 0 := by
      dsimp only [f]
      by_cases low : i < 34
      · have he : δ (σ i) = 0 := inactive_deriv h r low (fun hx => mem (List.mem_toFinset.mpr hx))
        rw [Derivation.leibniz_pow,he]
        simp
      · have z : digit n i = 0 := by
          rcases (show i = 34 ∨ i = 35 from by omega) with rfl|rfl <;> assumption
        rw [z,pow_zero]
        simp
    exact (congrArg (fun x : K => x * ∏ j ∈ S.erase i, f j) zero).trans (zero_mul _)
  change δ (∏ i ∈ S, f i) = _
  rw [finite_deriv,← Finset.sum_subset sub vanish,
      ← List.sum_toFinset _ (show active55.Nodup by decide)]
  apply Finset.sum_congr rfl
  intro i hi
  have mem := List.mem_toFinset.mp hi
  obtain ⟨il,sl⟩ := active_range i mem
  change δ (σ i ^ digit n i) * (∏ j ∈ S.erase i, σ j ^ digit n j) =
    (digit n i : K) * value σ (replace55 n i)
  rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
  by_cases ne : digit n i = 0
  · rw [ne,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
  · have de : δ (σ i) = σ (successor55 i) := active_deriv h r mem
    rw [de,replace55,value_add σ (good_erase a ne) (good_atom _ sl) lt,
      value_atom σ _ sl,erase_value σ il ne]
    ring

end QSR.Integration.Ord.AxisField.Lower.Pack
