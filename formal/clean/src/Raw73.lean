import Data73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η l : F}
    {σ : ℕ → F} {n m : ℕ} {p : Raw}

theorem gap73 (st : Reduces O t 0) (se : Reduces O η 0) (ne : η ≠ 0)
    (sm : Reduces O (t^2/η) 0) (sa : η^3/l ∈ O) (sb : t^4/l ∈ O)
    {a b : ℕ} (ha : a+b ≤ n) (hb : a+2*b ≤ n+2) (hc : b ≤ 4)
    {z : F} (mz : t^a * η^b * z ∈ O) :
    Reduces O (t^n * η^4/l * z) 0 := by
  have ra := Reduces.self (⟨_,sa⟩ : O)
  have rb := Reduces.self (⟨_,sb⟩ : O)
  have rz := Reduces.self (⟨_,mz⟩ : O)
  dsimp only at ra rb rz
  interval_cases b
  · have r := (((st.pow (n-a)).mul se).mul ra).mul rz
    rw [mul_zero,zero_mul,zero_mul] at r
    convert r using 1
    rw [show t^n = t^(n-a) * t^a by rw [← pow_add,Nat.sub_add_cancel (by omega : a ≤ n)]]
    ring
  · have r := ((st.pow (n-a)).mul ra).mul rz
    rw [zero_pow (by omega : n-a ≠ 0),zero_mul,zero_mul] at r
    convert r using 1
    rw [show t^n = t^(n-a) * t^a by rw [← pow_add,Nat.sub_add_cancel (by omega : a ≤ n)]]
    ring
  · have r := (((st.pow (n-(a+2))).mul sm).mul ra).mul rz
    rw [mul_zero,zero_mul,zero_mul] at r
    convert r using 1
    rw [show t^n = t^(n-(a+2)) * t^(a+2) by rw [← pow_add,Nat.sub_add_cancel (by omega : a+2 ≤ n)],pow_add]
    rw [div_eq_mul_inv (t^2)]
    have h : η⁻¹ * η = 1 := inv_mul_cancel₀ ne
    linear_combination -(t^(n-(a+2))*t^a*t^2*η^4/l*z) * h
  · have r := (((st.pow (n-(a+4))).mul (sm.pow 2)).mul ra).mul rz
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_mul] at r
    convert r using 1
    rw [show t^n = t^(n-(a+4)) * t^(a+4) by rw [← pow_add,Nat.sub_add_cancel (by omega : a+4 ≤ n)],pow_add]
    rw [div_eq_mul_inv (t^2)]
    have h : (η⁻¹ * η)^2 = 1 := by rw [inv_mul_cancel₀ ne,one_pow]
    linear_combination -(t^(n-(a+4))*t^a*t^4*η^4/l*z) * h
  · have r := ((st.pow (n-(a+4))).mul rb).mul rz
    rw [zero_pow (by omega : n-(a+4) ≠ 0),zero_mul,zero_mul] at r
    convert r using 1
    rw [show t^n = t^(n-(a+4)) * t^(a+4) by rw [← pow_add,Nat.sub_add_cancel (by omega : a+4 ≤ n)],pow_add]
    ring

theorem mono73 (st : Reduces O t 0) (se : Reduces O η 0) (ne : η ≠ 0)
    (sm : Reduces O (t^2/η) 0) (sa : η^3/l ∈ O) (sb : t^4/l ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (ok : cost73 n m = true) :
    Reduces O (t^n * η^4/l * Pack.value σ m) 0 := by
  simp only [cost73,Bool.and_eq_true,Nat.ble_eq] at ok
  apply gap73 st se ne sm sa sb ok.1.1 ok.1.2 ok.2
  have u : ∏ i ∈ Finset.range 36, (t ^ wt68 i * η ^ speed70 i * σ i)^digit m i ∈ O := by
    apply O.prod_mem
    intro i hi
    exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at u
  rw [cost_sumx,cost_sumx]
  exact u

end QSR.Integration.Ord.AxisField.Lower
