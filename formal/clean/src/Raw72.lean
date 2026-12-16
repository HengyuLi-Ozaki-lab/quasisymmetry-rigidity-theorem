import Cost72
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n j m : ℕ} {p : Raw}

theorem gap72 (st : Reduces O t 0) (se : Reduces O η 0) (ne : η ≠ 0)
    (sm : Reduces O (t^2/η) 0) {a b : ℕ} (ha : a ≤ n)
    (hb : a+2*b ≤ n+2*j) (hc : a+b+1 ≤ n+j)
    {z : F} (mz : t^a * η^b * z ∈ O) :
    Reduces O (t^n * η^j * z) 0 := by
  let u := (⟨_,mz⟩ : O)
  by_cases h : b ≤ j
  · have q := ((st.pow (n-a)).mul (se.pow (j-b))).mul (Reduces.self u)
    dsimp only [u] at q
    rw [show t^(n-a) * η^(j-b) * (t^a * η^b * z) =
        (t^(n-a)*t^a)*(η^(j-b)*η^b)*z by ring,← pow_add,← pow_add,
        Nat.sub_add_cancel ha,Nat.sub_add_cancel h] at q
    by_cases e : n-a=0
    · rwa [zero_pow (by omega : j-b ≠ 0),mul_zero,zero_mul] at q
    rwa [zero_pow e,zero_mul,zero_mul] at q
  have q := ((st.pow (n-(a+2*(b-j)))).mul (sm.pow (b-j))).mul (Reduces.self u)
  rw [zero_pow (by omega : b-j ≠ 0),mul_zero,zero_mul] at q
  dsimp only [u] at q
  have q₀ : η^b / η^(b-j) = η^j := by
    apply (div_eq_iff (pow_ne_zero _ ne)).mpr
    rw [← pow_add,Nat.add_sub_of_le (by omega : j ≤ b)]
  rw [div_pow,← pow_mul,show t^(n-(a+2*(b-j))) * (t^(2*(b-j))/η^(b-j)) * (t^a * η^b * z) =
      (t^(n-(a+2*(b-j)))*(t^a*t^(2*(b-j)))) * (η^b/η^(b-j)) * z by ring,
    q₀,← pow_add,← pow_add,Nat.sub_add_cancel (by omega : a+2*(b-j) ≤ n)] at q
  exact q

theorem mono72 (st : Reduces O t 0) (se : Reduces O η 0) (ne : η ≠ 0)
    (sm : Reduces O (t^2/η) 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (ok : cost72 n j m = true) :
    Reduces O (t^n * η^j * Pack.value σ m) 0 := by
  simp only [cost72,Bool.and_eq_true,Nat.ble_eq] at ok
  apply gap72 st se ne sm ok.1.1 ok.1.2 ok.2
  have u : ∏ i ∈ Finset.range 36, (t ^ wt68 i * η ^ speed70 i * σ i)^digit m i ∈ O := by
    apply O.prod_mem
    intro i hi
    exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at u
  rw [cost_sumx,cost_sumx]
  exact u

end QSR.Integration.Ord.AxisField.Lower
