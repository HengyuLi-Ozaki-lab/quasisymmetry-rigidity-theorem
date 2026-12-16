import BodyMixedField

/-! The mixed curl detects the final cubic coefficient. On the Y-linear
slot the derivative of the unknown pure-X coefficient cannot occur.
After it is fixed as a function, differentiation also recovers that slot. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

variable {p : ℝ → AtPoint} {w : Params ℝ ℝ} {l : Fin 5 → ℝ}
    {F V B X W G : ℝ → Jets}
variable (a : Trial p w l F V B) (b : Trial p w l X W G)
    (low : ∀ s n, n ≤ 2 → ∀ j, F s n j = X s n j)

variable (vl : ∀ s n, n ≤ 2 → ∀ j, V s n j = W s n j)
    (hT : ∀ s j, (F s 3 j).1 = (X s 3 j).1)
    (hU : ∀ s j, (F s 3 j).2.1 = (X s 3 j).2.1)
    (tail : ∀ s j, 1 ≤ j → F s 3 j = X s 3 j)

theorem mixed_columns {U R : Jets}
    (low : ∀ n, n ≤ 2 → ∀ j, U n j = R n j)
    (support : ∀ j, 1 < j → U 1 j = 0) :
    Below (dX U) (dX R) 2 ∧ Below (dY U) (dY R) 2 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro n hn j
    rw [dX,dX,low _ (by omega)]
  · intro j hj
    by_cases he : j = 1
    · simp [dX,he,scale]
    · simp [dX,support j (by omega),scale]
  · intro n hn j
    rw [dY,dY,low _ (by omega)]
  · intro j hj
    simp [dY,support (j+1) (by omega),scale]

include a b low hU tail

theorem mixed_jump (s : ℝ) :
    curl (p s) (F s) (B s) 1 - curl (p s) (X s) (G s) 1 =
      6*(p s).c*(p s).x^2*((F s 3 0).2.2 - (X s 3 0).2.2) := by
  obtain ⟨fx,fy⟩ := mixed_columns (low s) ((a.test s).outF 1 (by decide))
  obtain ⟨bx,byy⟩ := mixed_columns (compare_B_low a b low s) ((a.test s).outB 1 (by decide))
  have z1 : ∀ v, (p s).metric 0 v = 0 := by simp [AtPoint.metric]
  have z2 : ∀ v, (p s).metric v 0 = 0 := by simp [AtPoint.metric]
  have dx := conv_split (p s).metric z1 z2 (by decide : 0 < 2) bx fy 1
  have dy := conv_split (p s).metric z1 z2 (by decide : 0 < 2) byy fx 1
  have ey : dY (F s) 2 1 = dY (X s) 2 1 := by rw [dY,dY,tail s _ (by decide)]
  have ex : dX (F s) 2 1 = dX (X s) 2 1 := by rw [dX,dX,tail s _ (by decide)]
  have eb : dY (B s) 2 1 = dY (G s) 2 1 := by
    rw [dY,dY,cubic_field_tail a b low tail s _ (by decide)]
  rw [curl,curl,sub_sub_sub_comm,dx,dy,ex,ey,eb]
  simp only [sub_self,add_zero,sub_zero]
  have step := cubic_field_one a b low tail s
  have u := congrArg (fun z : Triple => z.2.1) step
  have v := congrArg (fun z : Triple => z.2.2) step
  simp only [Prod.snd_sub,Prod.fst_sub,scale,hU s 0,sub_self,mul_zero] at u v
  norm_num [dX,dY,(a.test s).right,AtPoint.metric,scale,eV,sub_eq_zero.mp u]
  linear_combination 2*(p s).x^2*v

include hT

theorem mixed_resolve (s : ℝ) (j : ℕ) : F s 3 j = X s 3 j := by
  by_cases hj : j = 0
  · subst j
    have h := mixed_jump a b low hU tail s
    rw [(a.test s).mixed,(b.test s).mixed,sub_self] at h
    have ne : 6*(p s).c*(p s).x^2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (p s).hc.ne') (pow_ne_zero 2 (p s).hx.ne')
    exact Prod.ext (hT s 0) (Prod.ext (hU s 0)
      (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left ne)))
  · exact tail s j (by omega)

include vl

theorem compare_order_three (s : ℝ) (n : ℕ) (hn : n ≤ 3) (j : ℕ) :
    F s n j = X s n j ∧ V s n j = W s n j ∧ B s n j = G s n j := by
  by_cases hz : n = 3
  · subst n
    have h := mixed_resolve a b low hT hU tail
    have v := cubic_velocity_eq a b s j (fun t => h t j)
    refine ⟨h s j,v,?_⟩
    by_cases hj : j ≤ 3
    · apply sub_eq_zero.mp
      rw [cubic_field_jump a b low s j hj, v, sub_self, zero_add]
      simp only [AtPoint.spin,h s,sub_self]
    · rw [(a.test s).outB _ le_rfl j (by omega),(b.test s).outB _ le_rfl j (by omega)]
  · have hn2 : n ≤ 2 := by omega
    exact ⟨low s n hn2 j,vl s n hn2 j,compare_B_low a b low s n hn2 j⟩

theorem compare_last (s : ℝ) (j : ℕ) :
    curl (p s) (F s) (B s) j = curl (p s) (X s) (G s) j := by
  have e := compare_order_three a b low vl hT hU tail s
  have f (n i : ℕ) (hn : n ≤ 2) : F s (n+1) i = X s (n+1) i :=
    (e _ (by omega) i).1
  have g (n i : ℕ) (hn : n ≤ 2) : B s (n+1) i = G s (n+1) i :=
    (e _ (by omega) i).2.2
  unfold curl conv
  congr 1 <;> refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun i _ => ?_
  all_goals
    have hl : n ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simp only [dX,dY,g n _ hl,f (2-n) _ (by omega)]

end QSR.Integration.Ord.Lead.Perm.Body
