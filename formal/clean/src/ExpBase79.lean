import Assembly77

/-! Exponential transcendence over a differential subfield with no
nonzero element of positive integral logarithmic derivative. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open Polynomial
variable {F : Type} [Field F] [Algebra ℂ F] {D : Derivation ℂ F F}
    {T : IntermediateField ℂ F} {z : F}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

private theorem exp_power79 (dz : D z = z) (n : ℕ) :
    D (z^n) = (n:F)*z^n := by
  induction n with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dz,ih,Nat.cast_succ]
    ring

private theorem exp_sum79 (dz : D z = z) (N : ℕ) (a b : ℕ → T)
    (hb : ∀ n, D (a n:F) = (b n:F))
    (zero : z^N + ∑ i ∈ Finset.range N, (a i:F)*z^i = 0) :
    let r := fun i : ℕ => b i + (i:T)*a i - (N:T)*a i
    ∑ i ∈ Finset.range N, (r i:F)*z^i = 0 := by
  intro r
  have e (i : ℕ) : (r i:F)*z^i = D ((a i:F)*z^i)-(N:F)*((a i:F)*z^i) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,exp_power79 dz,hb]
    change ((b i:F)+(i:F)*(a i:F)-(N:F)*(a i:F))*z^i = _
    ring
  have diff := congrArg D zero
  rw [Derivation.map_add,exp_power79 dz,map_sum,Derivation.map_zero] at diff
  have same := congrArg (fun x : F => (N:F)*x) zero
  simp only [mul_add,mul_zero] at same
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum]
  exact sub_eq_zero.mpr (add_left_cancel (diff.trans same.symm))

private theorem exp_constant79 (N : ℕ) (hn : 0 < N) (r : ℕ → T)
    (min : (minpoly T z).natDegree = N)
    (zero : ∑ i ∈ Finset.range N, (r i:F)*z^i = 0) :
    r 0 = 0 := by
  let Q : T[X] := ∑ i ∈ Finset.range N, C (r i)*Polynomial.X^i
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

theorem exponential_trans79 (zn : z ≠ 0) (dz : D z = z)
    (stable : ∀ x ∈ T, D x ∈ T)
    (noexp : ∀ n : ℕ, 0 < n → ∀ x ∈ T, x ≠ 0 → D x ≠ (n:F)*x) :
    Transcendental T z := by
  intro alg
  let P := minpoly T z
  let N := P.natDegree
  let a := P.coeff
  have hn : 0 < N := minpoly.natDegree_pos alg.isIntegral
  let b (i : ℕ) : T := ⟨D (a i:F),stable _ (a i).2⟩
  have root : z^N + ∑ i ∈ Finset.range N, (a i:F)*z^i = 0 := by
    have h := congrArg (aeval z) (minpoly.monic alg.isIntegral).as_sum
    simp only [minpoly.aeval,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C] at h
    exact h.symm
  let r := fun i : ℕ => b i+(i:T)*a i-(N:T)*a i
  have zero := exp_sum79 dz N a b (fun _ => rfl) root
  have value := exp_constant79 (z:=z) N hn r rfl zero
  simp only [r,Nat.cast_zero,zero_mul,add_zero,sub_eq_zero] at value
  have an : (a 0:F) ≠ 0 := (map_ne_zero (algebraMap T F)).mpr
    (minpoly.coeff_zero_ne_zero alg.isIntegral zn)
  exact noexp N hn _ (a 0).2 an (congrArg (fun x : T => (x : F)) value)

end QSR.Integration.Ord.AxisField.Lower
