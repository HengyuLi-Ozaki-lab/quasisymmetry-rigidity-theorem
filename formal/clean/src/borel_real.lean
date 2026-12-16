import Mathlib

/-! Borel's point-jet realization on the real line by scaled compactly supported monomials. -/
noncomputable section
namespace QSR.Whitney
open Filter Set
open scoped ContDiff Topology

private lemma finite_order (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private def mon (n : ℕ) (x : ℝ) := x ^ n / n.factorial

private lemma mon_smooth (n : ℕ) : ContDiff ℝ ∞ (mon n) := by
  unfold mon
  exact (contDiff_id.pow n).div_const _

private lemma mon_deriv (n : ℕ) : deriv (mon (n+1)) = mon n := by
  funext x
  unfold mon
  rw [deriv_div_const, deriv_pow, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
  all_goals ring

private lemma zero_iter (k : ℕ) : iteratedDeriv k (fun _ : ℝ => (0:ℝ)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ']
    simpa using ih

private lemma mon_jet (n k : ℕ) : iteratedDeriv k (mon n) 0 = if n=k then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [mon]
    | succ k =>
      rw [iteratedDeriv_succ']
      have : deriv (mon 0) = (fun _ : ℝ => (0:ℝ)) := by
        change deriv (fun x : ℝ => x^0 / (Nat.factorial 0 : ℝ)) = _
        simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
        funext x
        exact deriv_const _ _
      simp [this,zero_iter]
  | succ n ih =>
    cases k with
    | zero => simp [mon]
    | succ k => simpa [iteratedDeriv_succ',mon_deriv] using ih k

private def cutoff : ContDiffBump (0 : ℝ) := default
private def basis (a : ℝ) (n : ℕ) (x : ℝ) := cutoff x * (a * mon n x)

private lemma basis_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (basis a n) :=
  cutoff.contDiff.mul (contDiff_const.mul (mon_smooth n))

private lemma basis_jet (a : ℝ) (n k : ℕ) :
    iteratedDeriv k (basis a n) 0 = if n=k then a else 0 := by
  have he : basis a n =ᶠ[𝓝 0] fun x => a * mon n x := by
    filter_upwards [cutoff.eventuallyEq_one] with x hx
    simp [basis,show cutoff x=1 from hx]
  rw [he.iteratedDeriv_eq k,iteratedDeriv_const_mul ((mon_smooth n).of_le (finite_order k)).contDiffAt,
      mon_jet]
  split <;> simp

private lemma basis_bound (a : ℝ) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv k (basis a n) x‖ ≤ C := by
  have hs : HasCompactSupport (basis a n) := cutoff.hasCompactSupport.mul_right
  obtain ⟨C,hC⟩ := (hs.iteratedFDeriv (𝕜:=ℝ) k).exists_bound_of_continuous
    ((basis_smooth a n).continuous_iteratedFDeriv (m:=k) (finite_order k))
  refine ⟨C, le_trans (norm_nonneg _) (hC 0), ?_⟩
  intro x
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC x

private def scaled (a r : ℝ) (n : ℕ) (x : ℝ) := r^n * basis a n (r⁻¹*x)

private lemma scaled_smooth (a r : ℝ) (n : ℕ) : ContDiff ℝ ∞ (scaled a r n) :=
  contDiff_const.mul ((basis_smooth a n).comp (contDiff_const.mul contDiff_id))

private lemma scaled_deriv (a r : ℝ) (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (scaled a r n) x = r^n * (r⁻¹)^k * iteratedDeriv k (basis a n) (r⁻¹*x) := by
  unfold scaled
  rw [iteratedDeriv_const_mul, iteratedDeriv_comp_const_mul, mul_assoc]
  · exact (basis_smooth a n).of_le (finite_order k)
  · exact (((basis_smooth a n).comp (contDiff_const.mul contDiff_id)).of_le (finite_order k)).contDiffAt

/-- Any prescribed sequence occurs as successive derivatives at zero of a smooth function on ℝ. -/
theorem borel_real (a : ℕ → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ n, iteratedDeriv n f 0 = a n := by
  classical
  choose C hpos hC using fun n k => basis_bound (a n) n k
  let M : ℕ → ℝ := fun n => 1 + ∑ k ∈ Finset.range n, C n k
  have Mone (n : ℕ) : 1 ≤ M n := by
    dsimp [M]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hpos n k)
  have Mpos (n : ℕ) : 0 < M n := lt_of_lt_of_le zero_lt_one (Mone n)
  have MC (n k : ℕ) (hk : k<n) : C n k ≤ M n := by
    have z := Finset.single_le_sum (s:=Finset.range n) (f:=C n) (fun i _ => hpos n i)
      (Finset.mem_range.mpr hk)
    dsimp [M]
    linarith
  let geo : ℕ → ℝ := fun n => (1/2:ℝ)^n
  let r : ℕ → ℝ := fun n => geo n / M n
  have gp (n : ℕ) : 0 < geo n := by dsimp [geo]; positivity
  have rp (n : ℕ) : 0 < r n := div_pos (gp n) (Mpos n)
  have rle (n : ℕ) : r n ≤ 1 := by
    apply (div_le_one (Mpos n)).2
    exact (pow_le_one₀ (by norm_num) (by norm_num) (n:=n)).trans (Mone n)
  let v : ℕ → ℕ → ℝ := fun k n => if k<n then geo n else (r n)^n * ((r n)⁻¹)^k * C n k
  let f : ℕ → ℝ → ℝ := fun n => scaled (a n) (r n) n
  have sm (n) : ContDiff ℝ ∞ (f n) := scaled_smooth _ _ _
  have su (k : ℕ) : Summable (v k) := by
    apply (summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [v,geo,hn]
  have bound (k n : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k (f n) x‖ ≤ v k n := by
    have hr : 0 < r n := rp n
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,show f n = scaled (a n) (r n) n from rfl,
      scaled_deriv,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (r n)^n*((r n)⁻¹)^k)]
    have pos : 0 ≤ (r n)^n*((r n)⁻¹)^k := by positivity
    refine (mul_le_mul_of_nonneg_left (hC n k _) pos).trans ?_
    dsimp [v]
    split_ifs with hk
    · have fac : (r n)^n*((r n)⁻¹)^k=(r n)^(n-k) := by
        rw [show (r n)^n=(r n)^(n-k)*(r n)^k by rw [← pow_add,Nat.sub_add_cancel hk.le]]
        rw [inv_pow, mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (rp n).ne'),mul_one]
      rw [fac]
      have shrink : (r n)^(n-k) ≤ r n := by
        simpa using pow_le_pow_of_le_one (rp n).le (rle n) (show 1 ≤ n-k by omega)
      calc
        _ ≤ r n * M n := mul_le_mul shrink (MC n k hk) (hpos n k) (rp n).le
        _ = geo n := div_mul_cancel₀ _ (Mpos n).ne'
    · rfl
  refine ⟨fun x => ∑' n, f n x, contDiff_tsum sm (fun k _ => su k) (fun k n x _ => bound k n x),?_⟩
  intro k
  have fj (n : ℕ) : iteratedDeriv k (f n) 0 = if n=k then a k else 0 := by
    rw [show f n = scaled (a n) (r n) n from rfl,scaled_deriv,mul_zero,basis_jet]
    by_cases hn : n=k
    · subst n
      simp [inv_pow,(rp k).ne']
    · simp [hn]
  have fre (n : ℕ) (hn : n ≠ k) : iteratedFDeriv ℝ k (f n) 0 = 0 := by
    rw [← norm_eq_zero,norm_iteratedFDeriv_eq_norm_iteratedDeriv,fj,if_neg hn,norm_zero]
  rw [iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_tsum_apply (N:=⊤) sm (fun k _ => su k) (fun k n x _ => bound k n x) (by simp),
    tsum_eq_single k fre,← iteratedDeriv_eq_iteratedFDeriv,fj,if_pos rfl]

#print axioms borel_real
end QSR.Whitney
