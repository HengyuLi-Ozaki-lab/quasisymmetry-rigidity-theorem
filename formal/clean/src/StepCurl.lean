import StepField

/-! The mixed curl coefficient fixes the last position component at every
degree k+2. Only the Y-linear magnetic coefficient is used in the jump,
so the derivative of the pure-X position coefficient is unnecessary at
that stage. Once the positions agree as functions, their rates agree. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data} {F V B X W G : ℝ → Jets}
variable (a : Trial k p w F V B) (b : Trial k p w X W G)
    (low : ∀ s n, n ≤ k+1 → ∀ j, F s n j = X s n j)
variable (vl : ∀ s n, n ≤ k+1 → ∀ j, V s n j = W s n j)
    (hT : ∀ s j, (F s (k+2) j).1 = (X s (k+2) j).1)
    (hU : ∀ s j, (F s (k+2) j).2.1 = (X s (k+2) j).2.1)
    (tail : ∀ s j, 1 ≤ j → F s (k+2) j = X s (k+2) j)

theorem mixed_columns {U R : Jets}
    (same : ∀ n, n ≤ k+1 → ∀ j, U n j = R n j)
    (support : ∀ j, 1 < j → U 1 j = 0) :
    Below (dX U) (dX R) (k+1) ∧ Below (dY U) (dY R) (k+1) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro n hn j
    rw [dX,dX,same _ (by omega)]
  · intro j hj
    by_cases he : j = 1
    · simp [dX,he,scale]
    · simp [dX,support j (by omega),scale]
  · intro n hn j
    rw [dY,dY,same _ (by omega)]
  · intro j hj
    simp [dY,support (j+1) (by omega),scale]

include a b low hU tail

theorem mixed_jump (s : ℝ) :
    curl k (p s) (F s) (B s) 1 - curl k (p s) (X s) (G s) 1 =
      ((k:ℝ)+2)*((k:ℝ)+1)*(p s).c*(p s).x^2*
        ((F s (k+2) 0).2.2 - (X s (k+2) 0).2.2) := by
  obtain ⟨fx,fy⟩ := mixed_columns (low s) ((a.test s).outF 1 (by omega))
  obtain ⟨bx,byy⟩ := mixed_columns (compare_B_low a b low s) ((a.test s).outB 1 (by omega))
  have z1 : ∀ v, (p s).metric 0 v = 0 := by simp [AtPoint.metric]
  have z2 : ∀ v, (p s).metric v 0 = 0 := by simp [AtPoint.metric]
  have dx := conv_split (p s).metric z1 z2 (Nat.succ_pos k) bx fy 1
  have dy := conv_split (p s).metric z1 z2 (Nat.succ_pos k) byy fx 1
  have ey : dY (F s) (k+1) 1 = dY (X s) (k+1) 1 := by
    rw [dY,dY,tail s _ (by decide)]
  have ex : dX (F s) (k+1) 1 = dX (X s) (k+1) 1 := by
    rw [dX,dX,tail s _ (by decide)]
  have eb : dY (B s) (k+1) 1 = dY (G s) (k+1) 1 := by
    rw [dY,dY,cubic_field_tail a b low tail s _ (by decide)]
  rw [curl,curl,sub_sub_sub_comm,dx,dy,ex,ey,eb]
  simp only [sub_self,add_zero,sub_zero]
  have step := cubic_field_one a b low tail s
  have u := congrArg (fun z : Triple => z.2.1) step
  have v := congrArg (fun z : Triple => z.2.2) step
  simp only [Prod.snd_sub,Prod.fst_sub,scale,hU s 0,sub_self,mul_zero] at u v
  norm_num [dX,dY,(a.test s).right,AtPoint.metric,scale,eV,sub_eq_zero.mp u]
  linear_combination ((k:ℝ)+1)*(p s).x^2*v

include hT

theorem mixed_resolve (s : ℝ) (j : ℕ) : F s (k+2) j = X s (k+2) j := by
  by_cases hj : j = 0
  · subst j
    have h := mixed_jump a b low hU tail s
    rw [(a.test s).mixed,(b.test s).mixed,sub_self] at h
    have ne : ((k:ℝ)+2)*((k:ℝ)+1)*(p s).c*(p s).x^2 ≠ 0 := by
      have hc := (p s).hc
      have hx := (p s).hx
      positivity
    exact Prod.ext (hT s 0) (Prod.ext (hU s 0)
      (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left ne)))
  · exact tail s j (by omega)

include vl

theorem compare_top (s : ℝ) (n : ℕ) (hn : n ≤ k+2) (j : ℕ) :
    F s n j = X s n j ∧ V s n j = W s n j ∧ B s n j = G s n j := by
  by_cases hz : n = k+2
  · subst n
    have h := mixed_resolve a b low hT hU tail
    have v := cubic_velocity_eq a b s j (fun t => h t j)
    refine ⟨h s j,v,?_⟩
    by_cases hj : j ≤ k+2
    · apply sub_eq_zero.mp
      rw [cubic_field_jump a b low s j hj, v, sub_self, zero_add]
      simp only [AtPoint.spin,h s,sub_self]
    · rw [(a.test s).outB _ le_rfl j (by omega),(b.test s).outB _ le_rfl j (by omega)]
  · have hn2 : n ≤ k+1 := by omega
    exact ⟨low s n hn2 j,vl s n hn2 j,compare_B_low a b low s n hn2 j⟩

theorem compare_last (s : ℝ) (j : ℕ) :
    curl k (p s) (F s) (B s) j = curl k (p s) (X s) (G s) j := by
  have e := compare_top a b low vl hT hU tail s
  have f (n i : ℕ) (hn : n ≤ k+1) : F s (n+1) i = X s (n+1) i :=
    (e _ (by omega) i).1
  have g (n i : ℕ) (hn : n ≤ k+1) : B s (n+1) i = G s (n+1) i :=
    (e _ (by omega) i).2.2
  unfold curl conv
  congr 1 <;> refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun i _ => ?_
  all_goals
    have hl : n ≤ k+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simp only [dX,dY,g n _ hl,f (k+1-n) _ (by omega)]

end QSR.Integration.Ord.Lead.Perm.Body.Step
