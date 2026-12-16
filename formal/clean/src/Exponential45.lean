import Assembly44

/-! A logarithmic derivative outside a coefficient field.
Differentiate a monic relation and subtract its leading rate. The
remaining polynomial has strictly smaller degree and therefore vanishes
coefficient by coefficient. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Polynomial
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F}
    {H T : IntermediateField ℂ F} {m z : F}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

private theorem exp_power (dz : d z = m*z) (n : ℕ) :
    d (z^n) = m*(n:F)*z^n := by
  induction n with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dz,ih,Nat.cast_succ]
    ring

private theorem exp_sum (hz : z ∈ H) (dz : d z = m*z) (N : ℕ) (a b : ℕ → T)
    (hb : ∀ n, d (a n:F)-m*(b n:F) ∈ H)
    (zero : z^N + ∑ i ∈ Finset.range N, (a i:F)*z^i = 0) :
    let r := fun i : ℕ => b i + (i:T)*a i - (N:T)*a i
    m*(∑ i ∈ Finset.range N, (r i:F)*z^i) ∈ H := by
  intro r
  have e (i : ℕ) : d ((a i:F)*z^i)-m*(N:F)*((a i:F)*z^i)-m*((r i:F)*z^i) ∈ H := by
    convert mul_mem (hb i) (pow_mem hz i) using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,exp_power dz]
    change _ - m*((((b i:F)+(i:F)*(a i:F)-(N:F)*(a i:F)))*z^i) = _
    ring
  have low := sum_mem (t:=Finset.range N) (fun i _ => e i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at low
  have diff := congrArg d zero
  rw [Derivation.map_add,exp_power dz,map_sum,Derivation.map_zero] at diff
  have same := congrArg (fun x : F => m*(N:F)*x) zero
  simp only [mul_add,mul_zero] at same
  have h := sub_eq_zero.mpr (add_left_cancel (diff.trans same.symm))
  rwa [h,zero_sub,neg_mem_iff] at low

private theorem exp_constant (N : ℕ) (hn : 0 < N) (r : ℕ → T)
    (min : (minpoly T z).natDegree = N)
    (zero : ∑ i ∈ Finset.range N, (r i:F)*z^i = 0) :
    r 0 = 0 := by
  let Q : T[X] := ∑ i ∈ Finset.range N, C (r i)*X^i
  have eq : aeval z Q = 0 := by
    simp only [Q,map_sum,map_mul,map_pow,aeval_C,aeval_X]
    exact zero
  have bound : Q.natDegree ≤ N-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  have vanish : Q = 0 := by
    by_contra ne
    have high := natDegree_le_of_dvd (minpoly.dvd T z eq) ne
    omega
  have val := congrArg (fun p : T[X] => p.coeff 0) vanish
  simp only [Q,finset_sum_coeff,coeff_C_mul_X_pow,coeff_zero,Finset.sum_ite_eq,
    Finset.mem_range,if_pos hn] at val
  exact val

theorem exponential_trans (le : T ≤ H) (mz : m ∉ H) (hz : z ∈ H) (zn : z ≠ 0)
    (dz : d z = m*z) (rates : ∀ x ∈ T, ∃ y ∈ T, d x - m*y ∈ H)
    (noexp : ∀ n : ℕ, 0 < n → ∀ x ∈ T, x ≠ 0 → d x - m*((n:F)*x) ∉ H) :
    Transcendental T z := by
  intro alg
  let P := minpoly T z
  let N := P.natDegree
  let a := P.coeff
  have hn : 0 < N := minpoly.natDegree_pos alg.isIntegral
  have valid (i : ℕ) : ∃ y : T, d (a i:F)-m*(y:F) ∈ H := by
    obtain ⟨y,hy,mem⟩ := rates _ (a i).2
    exact ⟨⟨y,hy⟩,mem⟩
  choose b hb using valid
  have root : z^N + ∑ i ∈ Finset.range N, (a i:F)*z^i = 0 := by
    have h := congrArg (aeval z) (minpoly.monic alg.isIntegral).as_sum
    simp only [minpoly.aeval,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C] at h
    exact h.symm
  let r := fun i : ℕ => b i+(i:T)*a i-(N:T)*a i
  have small := exp_sum hz dz N a b hb root
  have zero : ∑ i ∈ Finset.range N, (r i:F)*z^i = 0 := by
    by_contra ne
    have mem := sum_mem (t:=Finset.range N) (fun i _ => mul_mem (le (r i).2) (pow_mem hz i))
    have bad := div_mem small mem
    apply mz
    rwa [mul_div_cancel_right₀ _ ne] at bad
  have value := exp_constant (z:=z) N hn r rfl zero
  simp only [r,Nat.cast_zero,zero_mul,add_zero,sub_eq_zero] at value
  have an : (a 0:F) ≠ 0 := (map_ne_zero (algebraMap T F)).mpr
    (minpoly.coeff_zero_ne_zero alg.isIntegral zn)
  apply noexp N hn _ (a 0).2 an
  have c := hb 0
  rw [value] at c
  exact c

end QSR.Integration.Ord.AxisField
