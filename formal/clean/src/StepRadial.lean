import BodyStepBase

/-! The three triangular pivots at degree k+2 in the normalized body frame.
Only derivatives of scalar tangential components are needed to pass from the
radial equation to the longitudinal equation. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data}
    {F V B X W G : ℝ → Jets}
variable (a : Trial k p w F V B) (b : Trial k p w X W G)
    (low : ∀ s n, n ≤ (k+1) → ∀ j, F s n j = X s n j)

private theorem metric_end (p : AtPoint) {A C D E : Jets}
    (x : Below A C (k+2)) (y : Below D E (k+2)) (j : ℕ) :
    conv p.metric A D (k+2) j - conv p.metric C E (k+2) j =
      (p.metric (A (k+2) j) (D 0 0) - p.metric (C (k+2) j) (D 0 0)) +
      (p.metric (A 0 0) (D (k+2) j) - p.metric (A 0 0) (E (k+2) j)) :=
  conv_split _ (by simp [AtPoint.metric]) (by simp [AtPoint.metric]) (by omega) x y j

private theorem tangent_rate {P : ℝ → Triple} {s : ℝ} (d : DifferentiableAt ℝ P s) :
    (deriv P s).1 = deriv (fun t => (P t).1) s :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s d.hasDerivAt).deriv.symm

include a b low

theorem compare_t (s : ℝ) (j : ℕ) : (F s (k+2) j).1 = (X s (k+2) j).1 := by
  by_cases hj : j ≤ (k+2)
  · have d : Below (radial (F s)) (radial (X s)) (k+2) := by
      constructor
      · intro n hn i
        rw [radial,radial,low s _ (by omega)]
      · intro i _
        simp [radial,scale]
    have c := metric_end (p s) (compare_num a b low s) d j
    rw [(a.test s).radialEq j hj,(b.test s).radialEq j hj,sub_self,num_axis a s] at c
    simp [radial,scale,AtPoint.metric,eT] at c
    apply mul_left_cancel₀ (show (k:ℝ)+2 ≠ 0 by positivity)
    linarith
  · rw [(a.test s).outF _ le_rfl j (by omega),(b.test s).outF _ le_rfl j (by omega)]

theorem compare_u (s : ℝ) (j : ℕ) : (F s (k+2) j).2.1 = (X s (k+2) j).2.1 := by
  by_cases hj : j ≤ (k+2)
  · have c := metric_end (p s) (compare_num a b low s) (compare_vel a b low s) j
    rw [(a.test s).pairEq j hj,(b.test s).pairEq j hj,sub_self,num_axis a s,(a.test s).base] at c
    simp [AtPoint.metric,eT] at c
    have t := compare_t a b low
    have sp : ((p s).spin (F s) (k+2) j).1 = ((p s).spin (X s) (k+2) j).1 := by
      unfold AtPoint.spin
      split <;> simp [scale,t s]
    have d := congrArg Prod.fst (num_delta a b low s j)
    simp only [Prod.fst_sub,Prod.fst_add,sp,sub_self,add_zero] at d
    have dt : (deriv (fun y => F y (k+2) j) s).1 = (deriv (fun y => X y (k+2) j) s).1 := by
      rw [tangent_rate (a.diff s (k+2) (by omega) le_rfl j),
          tangent_rate (b.diff s (k+2) (by omega) le_rfl j)]
      exact congrArg (fun q => deriv q s) (funext (fun y => t y j))
    have v : (V s (k+2) j).1 - (W s (k+2) j).1 = (X s (k+2) j).2.1 - (F s (k+2) j).2.1 := by
      rw [a.vel s (k+2) (by omega) le_rfl,b.vel s (k+2) (by omega) le_rfl]
      simp only [AtPoint.conn,dt]
      ring
    linarith
  · rw [(a.test s).outF _ le_rfl j (by omega),(b.test s).outF _ le_rfl j (by omega)]

theorem compare_v (s : ℝ) (j : ℕ) (hj : j ≤ (k+1)) :
    (F s (k+2) (j+1)).2.2 = (X s (k+2) (j+1)).2.2 := by
  have dx : Change (dX (F s)) (dX (X s)) (k+1) j eU
      (dX (F s) (k+1) j - dX (X s) (k+1) j) := by
    refine ⟨⟨?_,?_⟩,?_,rfl⟩
    · intro n hn i
      rw [dX,dX,low s _ (by omega)]
    · intro i hi
      by_cases eqi : i = 1
      · simp [eqi,dX,scale]
      · simp [dX,(a.test s).outF 1 (by omega) i (by omega),scale]
    · simp [dX,(a.test s).left,scale]
  have dy : Change (dY (F s)) (dY (X s)) (k+1) j eV
      (dY (F s) (k+1) j - dY (X s) (k+1) j) := by
    refine ⟨⟨?_,?_⟩,?_,rfl⟩
    · intro n hn i
      rw [dY,dY,low s _ (by omega)]
    · intro i hi
      simp [dY,(a.test s).outF 1 (by omega) (i+1) (by omega),scale]
    · simp [dY,(a.test s).right,scale]
  have v := compare_vel a b low s
  have z : Change (V s) (W s) (k+1) j eT 0 :=
    ⟨⟨fun n hn => v.same n (by omega),v.axis⟩,(a.test s).base,
      sub_eq_zero.mpr (v.same (k+1) (by omega) j)⟩
  have d := dot_split (by omega : 0 < (k+1)) z (cross_split (by omega) dx dy)
  rw [(a.test s).volumeEq j hj,(b.test s).volumeEq j hj,sub_self] at d
  simp [dot,cross,eT,eU,eV,dX,dY,scale,compare_u a b low s] at d
  apply mul_left_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
  linarith

theorem compare_low :
    (∀ s n, n ≤ (k+1) → ∀ j, V s n j = W s n j) ∧
    (∀ s j, (F s (k+2) j).1 = (X s (k+2) j).1) ∧
    (∀ s j, (F s (k+2) j).2.1 = (X s (k+2) j).2.1) ∧
    ∀ s j, 1 ≤ j → F s (k+2) j = X s (k+2) j := by
  have t := compare_t a b low
  have u := compare_u a b low
  refine ⟨fun s n hn => (compare_vel a b low s).same n (by omega),t,u,?_⟩
  rintro s (_|j) hj
  · omega
  by_cases small : j ≤ (k+1)
  · exact Prod.ext (t _ _) (Prod.ext (u _ _) (compare_v a b low s j small))
  · rw [(a.test s).outF _ le_rfl _ (by omega),(b.test s).outF _ le_rfl _ (by omega)]

end QSR.Integration.Ord.Lead.Perm.Body.Step
