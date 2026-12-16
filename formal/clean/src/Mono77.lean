import Cost77

/-! Two independent ways for the scaled monomial to vanish. The combined
weight can be strictly below budget, or a curvature derivative can occur
with positive exponent. In neither case is η/t² assumed to be a unit. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n j m : ℕ}

theorem marked_product77
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * σ i ∈ O ∧
      (mark77 i = true → Reduces O (t ^ wt77 i * η ^ speed77 i * σ i) 0))
    (m : ℕ) :
    let z := t^(cost63 wt77 m 36) * η^(cost63 speed77 m 36) * Pack.value σ m
    z ∈ O ∧ (factor77 m = true → Reduces O z 0) := by
  intro z
  let a (i : ℕ) := (t^wt77 i * η^speed77 i * σ i)^digit m i
  have prod {s : Finset ℕ} (le : s ⊆ Finset.range 36) : ∏ i ∈ s, a i ∈ O := by
    apply O.prod_mem
    intro i hi
    exact O.pow_mem (slots i (Finset.mem_range.mp (le hi))).1 _
  have eq : z = ∏ i ∈ Finset.range 36, a i := by
    simp only [z,a,cost_sumx,Pack.value,mul_pow,← pow_mul,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [eq]
  refine ⟨prod (Finset.Subset.refl _),?_⟩
  intro flag
  simp only [factor77,List.any_eq_true,List.mem_range,Bool.and_eq_true,Nat.ble_eq] at flag
  obtain ⟨i,hi,mark,pos⟩ := flag
  have sm : Reduces O (a i) 0 := by
    simpa only [zero_pow (by omega : digit m i ≠ 0)] using
      ((slots i hi).2 mark).pow (digit m i)
  have rest := prod (Finset.erase_subset i (Finset.range 36))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]
  have val := sm.mul (Reduces.self (⟨_,rest⟩ : O))
  rw [zero_mul] at val
  exact val

theorem mono77 (st : Reduces O t 0) (nt : t ≠ 0) (bd : η/t^2 ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * σ i ∈ O ∧
      (mark77 i = true → Reduces O (t ^ wt77 i * η ^ speed77 i * σ i) 0))
    (ok : cost77 n j m = true) : Reduces O (t^n * η^j * Pack.value σ m) 0 := by
  let a := cost63 wt77 m 36
  let b := cost63 speed77 m 36
  let i := n + 2*(j-b) - a
  change (Nat.ble b j && Nat.ble (a+2*b) (n+2*j) &&
    (Nat.ble (a+2*b+1) (n+2*j) || factor77 m)) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨hb,le⟩,gap⟩ := ok
  have pow : t^i*t^a = t^n*(t^2)^(j-b) := by
    rw [← pow_mul,← pow_add,← pow_add,show i+a = n+2*(j-b) by unfold i;omega]
  have factor : t^n * η^j * Pack.value σ m =
      (t^i * (η/t^2)^(j-b)) * (t^a * η^b * Pack.value σ m) := by
    rw [div_pow,show t^i * (η^(j-b)/(t^2)^(j-b)) * (t^a*η^b*Pack.value σ m) =
      ((t^i*t^a)/(t^2)^(j-b)) * (η^(j-b)*η^b) * Pack.value σ m by ring,
      pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ nt)),← pow_add,Nat.sub_add_cancel hb]
  rw [factor]
  obtain ⟨whole,marked⟩ := marked_product77 slots m
  have pref := (st.pow i).mul (Reduces.self (⟨_,O.pow_mem bd (j-b)⟩ : O))
  rcases gap with strict|flag
  · have out := pref.mul (Reduces.self (⟨_,whole⟩ : O))
    rw [zero_pow (by unfold i; omega : i ≠ 0),zero_mul,zero_mul] at out
    exact out
  · have out := pref.mul (marked flag)
    rw [mul_zero] at out
    exact out

end QSR.Integration.Ord.AxisField.Lower
