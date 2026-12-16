import BodyCompareBase

/-! The three triangular pivots at degree three in the normalized body frame.
Only derivatives of scalar tangential components are needed to pass from the
radial equation to the longitudinal equation. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

variable {p : ℝ → AtPoint} {w : Params ℝ ℝ} {l : Fin 5 → ℝ}
    {F V B X W G : ℝ → Jets}
variable (a : Trial p w l F V B) (b : Trial p w l X W G)
    (low : ∀ s n, n ≤ 2 → ∀ j, F s n j = X s n j)

private theorem metric_end (p : AtPoint) {A C D E : Jets}
    (x : Below A C 3) (y : Below D E 3) (j : ℕ) :
    conv p.metric A D 3 j - conv p.metric C E 3 j =
      (p.metric (A 3 j) (D 0 0) - p.metric (C 3 j) (D 0 0)) +
      (p.metric (A 0 0) (D 3 j) - p.metric (A 0 0) (E 3 j)) :=
  conv_split _ (by simp [AtPoint.metric]) (by simp [AtPoint.metric]) (by decide) x y j

private theorem tangent_rate {P : ℝ → Triple} {s : ℝ} (d : DifferentiableAt ℝ P s) :
    (deriv P s).1 = deriv (fun t => (P t).1) s :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s d.hasDerivAt).deriv.symm

include a b low

theorem compare_t (s : ℝ) (j : ℕ) : (F s 3 j).1 = (X s 3 j).1 := by
  by_cases hj : j ≤ 3
  · have d : Below (radial (F s)) (radial (X s)) 3 := by
      constructor
      · intro n hn i
        rw [radial,radial,low s _ (by omega)]
      · intro i _
        simp [radial,scale]
    have c := metric_end (p s) (compare_num a b low s) d j
    rw [(a.test s).radialEq j hj,(b.test s).radialEq j hj,sub_self,num_axis a s] at c
    simp [radial,scale,AtPoint.metric,eT] at c
    linarith
  · rw [(a.test s).outF _ le_rfl j (by omega),(b.test s).outF _ le_rfl j (by omega)]

theorem compare_u (s : ℝ) (j : ℕ) : (F s 3 j).2.1 = (X s 3 j).2.1 := by
  by_cases hj : j ≤ 3
  · have c := metric_end (p s) (compare_num a b low s) (compare_vel a b low s) j
    rw [(a.test s).pairEq j hj,(b.test s).pairEq j hj,sub_self,num_axis a s,(a.test s).base] at c
    simp [AtPoint.metric,eT] at c
    have t := compare_t a b low
    have sp : ((p s).spin (F s) 3 j).1 = ((p s).spin (X s) 3 j).1 := by
      unfold AtPoint.spin
      split <;> simp [scale,t s]
    have d := congrArg Prod.fst (num_delta a b low s j)
    simp only [Prod.fst_sub,Prod.fst_add,sp,sub_self,add_zero] at d
    have dt : (deriv (fun y => F y 3 j) s).1 = (deriv (fun y => X y 3 j) s).1 := by
      rw [tangent_rate (a.diff s 3 (by decide) le_rfl j),
          tangent_rate (b.diff s 3 (by decide) le_rfl j)]
      exact congrArg (fun q => deriv q s) (funext (fun y => t y j))
    have v : (V s 3 j).1 - (W s 3 j).1 = (X s 3 j).2.1 - (F s 3 j).2.1 := by
      rw [a.vel s 3 (by decide) le_rfl,b.vel s 3 (by decide) le_rfl]
      simp only [AtPoint.conn,dt]
      ring
    linarith
  · rw [(a.test s).outF _ le_rfl j (by omega),(b.test s).outF _ le_rfl j (by omega)]

theorem compare_v (s : ℝ) (j : ℕ) (hj : j ≤ 2) :
    (F s 3 (j+1)).2.2 = (X s 3 (j+1)).2.2 := by
  have dx : Change (dX (F s)) (dX (X s)) 2 j eU
      (dX (F s) 2 j - dX (X s) 2 j) := by
    refine ⟨⟨?_,?_⟩,?_,rfl⟩
    · intro n hn i
      rw [dX,dX,low s _ (by omega)]
    · intro i hi
      by_cases k : i = 1
      · simp [k,dX,scale]
      · simp [dX,(a.test s).outF 1 (by decide) i (by omega),scale]
    · simp [dX,(a.test s).left,scale]
  have dy : Change (dY (F s)) (dY (X s)) 2 j eV
      (dY (F s) 2 j - dY (X s) 2 j) := by
    refine ⟨⟨?_,?_⟩,?_,rfl⟩
    · intro n hn i
      rw [dY,dY,low s _ (by omega)]
    · intro i hi
      simp [dY,(a.test s).outF 1 (by decide) (i+1) (by omega),scale]
    · simp [dY,(a.test s).right,scale]
  have v := compare_vel a b low s
  have z : Change (V s) (W s) 2 j eT 0 :=
    ⟨⟨fun n hn => v.same n (by omega),v.axis⟩,(a.test s).base,
      sub_eq_zero.mpr (v.same _ (by decide) j)⟩
  have d := dot_split (by decide : 0 < 2) z (cross_split (by decide) dx dy)
  rw [(a.test s).volumeEq j hj,(b.test s).volumeEq j hj,sub_self] at d
  simp [dot,cross,eT,eU,eV,dX,dY,scale,compare_u a b low s] at d
  apply mul_left_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
  linarith

theorem compare_low :
    (∀ s n, n ≤ 2 → ∀ j, V s n j = W s n j) ∧
    (∀ s j, (F s 3 j).1 = (X s 3 j).1) ∧
    (∀ s j, (F s 3 j).2.1 = (X s 3 j).2.1) ∧
    ∀ s j, 1 ≤ j → F s 3 j = X s 3 j := by
  have t := compare_t a b low
  have u := compare_u a b low
  refine ⟨fun s n hn => (compare_vel a b low s).same n (by omega),t,u,?_⟩
  rintro s (_|j) hj
  · omega
  by_cases k : j ≤ 2
  · exact Prod.ext (t _ _) (Prod.ext (u _ _) (compare_v a b low s j k))
  · rw [(a.test s).outF _ le_rfl _ (by omega),(b.test s).outF _ le_rfl _ (by omega)]

end QSR.Integration.Ord.Lead.Perm.Body
