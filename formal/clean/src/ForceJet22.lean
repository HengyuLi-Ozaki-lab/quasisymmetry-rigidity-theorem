import Cost22

/-! A normal derivative evaluated on the physical jet is bounded by its
Cartesian sum of squares. The ambient norm on V is the supremum norm. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.FrontCarleman Set Finset

theorem jetSq_nn (U : Target.Field) (x : V) : 0 ≤ jetSq U x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem normal_jet_le (U : Target.Field) (x v : V) :
    ‖fderiv ℝ U x v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 * jetSq U x := by
  have sq (i j : Idx) : (fieldJet U x i j)^2 ≤ jetSq U x := by
    have left : (fieldJet U x i j)^2 ≤ ∑ a : Idx, (fieldJet U x i a)^2 :=
      single_le_sum (f:=fun a : Idx => (fieldJet U x i a)^2)
        (fun _ _ => sq_nonneg _) (mem_univ j)
    exact left.trans (single_le_sum
      (f:=fun b : Idx => ∑ a : Idx, (fieldJet U x b a)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  have row (i : Idx) : ‖fderiv ℝ U x (basisVec i)‖ ≤ Real.sqrt (jetSq U x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (sq i j)
  have rec : ∑ i, v i • basisVec i = v := by
    funext i
    simp [basisVec,Finset.sum_apply,Pi.single_apply]
  have bd : ‖fderiv ℝ U x v‖ ≤ 3 * ‖v‖ * Real.sqrt (jetSq U x) := by
    calc
      _ = ‖∑ i, v i • (fderiv ℝ U x) (basisVec i)‖ := by
        conv => lhs; rw [← rec,map_sum]
        simp only [map_smul]
      _ ≤ ∑ i, ‖v i • (fderiv ℝ U x) (basisVec i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Idx, ‖v‖ * Real.sqrt (jetSq U x) := by
        apply sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm v i) (row i) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [Fin.sum_univ_three]; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) bd 2).trans_eq (by
    rw [mul_pow,Real.sq_sqrt (jetSq_nn U x)])

theorem dual_sq_le (A : V →L[ℝ] ℝ) (v : V) : (A v)^2 ≤ ‖A‖^2 * ‖v‖^2 := by
  simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2

theorem force_jet_le (R Q : V →L[ℝ] ℝ) (U : Target.Field) (x N : V) :
    (R (U x) + Q (fderiv ℝ U x N))^2 ≤
      (2 * (‖R‖^2 + ‖Q‖^2 * (3*‖N‖)^2)) * (‖U x‖^2 + jetSq U x) := by
  have nr := dual_sq_le R (U x)
  have nq := (dual_sq_le Q (fderiv ℝ U x N)).trans
    (mul_le_mul_of_nonneg_left (normal_jet_le U x N) (sq_nonneg _))
  have nn := jetSq_nn U x
  nlinarith only [nr,nq,sq_nonneg (R (U x) - Q (fderiv ℝ U x N)),
    mul_nonneg (sq_nonneg ‖R‖) nn,
    mul_nonneg (mul_nonneg (sq_nonneg ‖Q‖) (sq_nonneg (3*‖N‖))) (sq_nonneg ‖U x‖)]

end QSR.DC.Rate
