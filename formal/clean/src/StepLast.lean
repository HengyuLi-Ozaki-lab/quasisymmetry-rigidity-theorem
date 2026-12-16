import StepCurl
import StepDivide

/-! Recovery of the pure-X component at degree k+2. The auxiliary position
sets just that binormal component to zero. It need not satisfy the mixed
curl equation or any differential condition on the missing coefficient. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data} {F V B : ℝ → Jets}

private theorem last_jump (a : Trial k p w F V B) (s : ℝ) (H R : Jets)
    (hf : ∀ n, n < k+2 → ∀ i, H n i = F s n i)
    (hv : ∀ n, n < k+2 → ∀ i, R n i = V s n i)
    (first0 : (H (k+2) 0).2.1 = (F s (k+2) 0).2.1)
    (zero : (H (k+2) 0).2.2 = 0)
    (tail : ∀ j, 1 ≤ j → H (k+2) j = F s (k+2) j)
    (rate : ∀ j, 1 ≤ j → j ≤ k+2 → R (k+2) j = V s (k+2) j) :
    let Y := divide k (p s) w (B s) H R
    curl k (p s) (F s) (B s) 1 - curl k (p s) H Y 1 =
      ((k:ℝ)+2)*((k:ℝ)+1)*(p s).c*(p s).x^2*(F s (k+2) 0).2.2 := by
  intro Y
  have delta (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ k+2) :
      B s (k+2) j - Y (k+2) j =
        (p s).spin (F s) (k+2) j - (p s).spin H (k+2) j := by
    change B s (k+2) j - divide k (p s) w (B s) H R (k+2) j = _
    rw [divide_delta a s H R hf hv j hk,rate j hj hk,sub_self,zero_add]
  have B2 : B s (k+2) 2 = Y (k+2) 2 := by
    apply sub_eq_zero.mp
    rw [delta 2 (by decide) (by omega)]
    simp only [AtPoint.spin,tail (2+1) (by decide),tail (2-1) (by decide),sub_self]
  have B1 : B s (k+2) 1 - Y (k+2) 1 =
      scale (((k:ℝ)+2)*(p s).c) (F s (k+2) 0 - H (k+2) 0) := by
    rw [delta 1 le_rfl (by omega)]
    norm_num [AtPoint.spin,tail 2 (by decide),scale]
    exact ⟨by ring,by ring,by ring⟩
  have fl : ∀ n, n ≤ k+1 → ∀ i, F s n i = H n i :=
    fun n hn i => (hf n (by omega) i).symm
  have bl : ∀ n, n ≤ k+1 → ∀ i, B s n i = Y n i :=
    fun n hn i => (lift_lo (k:=k) (B s) _ (by omega : n < k+2) i).symm
  obtain ⟨fx,fy⟩ := mixed_columns fl ((a.test s).outF 1 (by omega))
  obtain ⟨bx,byy⟩ := mixed_columns bl ((a.test s).outB 1 (by omega))
  have z1 : ∀ v, (p s).metric 0 v = 0 := by simp [AtPoint.metric]
  have z2 : ∀ v, (p s).metric v 0 = 0 := by simp [AtPoint.metric]
  have dx := conv_split (p s).metric z1 z2 (Nat.succ_pos k) bx fy 1
  have dy := conv_split (p s).metric z1 z2 (Nat.succ_pos k) byy fx 1
  have ey : dY (F s) (k+1) 1 = dY H (k+1) 1 := by rw [dY,dY,tail _ (by decide)]
  have ex : dX (F s) (k+1) 1 = dX H (k+1) 1 := by rw [dX,dX,tail _ (by decide)]
  have eb : dY (B s) (k+1) 1 = dY Y (k+1) 1 := by rw [dY,dY,B2]
  rw [curl,curl,sub_sub_sub_comm,dx,dy,ex,ey,eb]
  simp only [sub_self,add_zero,sub_zero]
  have u := congrArg (fun z : Triple => z.2.1) B1
  have v := congrArg (fun z : Triple => z.2.2) B1
  simp only [Prod.snd_sub,Prod.fst_sub,scale,first0,zero,sub_self,mul_zero,sub_zero] at u v
  norm_num [dX,dY,(a.test s).right,AtPoint.metric,scale,eV,sub_eq_zero.mp u]
  linear_combination ((k:ℝ)+1)*(p s).x^2*v

theorem recover_last (a : Trial k p w F V B)
    (hu : ∀ s j, j ≤ k+2 → first k p w F V s j = (F s (k+2) j).2.1)
    (tail : ∀ s j, 1 ≤ j → j ≤ k+2 → exceptZero k p w F V s j = F s (k+2) j)
    (s : ℝ) : last k p w F V B s = (F s (k+2) 0).2.2 := by
  let P := exceptZero k p w F V
  let H := lift k (F s) (P s)
  let R := speed k p V P s
  have lowerF (n : ℕ) (hn : n < k+2) (i : ℕ) : H n i = F s n i :=
    lift_lo _ _ hn i
  have lowerV (n : ℕ) (hn : n < k+2) (i : ℕ) : R n i = V s n i :=
    lift_lo _ _ hn i
  have head : H (k+2) 0 = P s 0 := lift_hi _ _ (by omega)
  have first0 : (H (k+2) 0).2.1 = (F s (k+2) 0).2.1 := by
    rw [head]
    exact hu s 0 (by omega)
  have zero : (H (k+2) 0).2.2 = 0 := by rw [head]; rfl
  have ft (j : ℕ) (hj : 1 ≤ j) : H (k+2) j = F s (k+2) j := by
    by_cases hk : j ≤ k+2
    · exact (lift_hi _ _ hk).trans (tail s j hj hk)
    · simp [H,lift,hk,(a.test s).outF _ le_rfl j (by omega)]
  have vt (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ k+2) : R (k+2) j = V s (k+2) j := by
    have eq : (fun t => P t j) = fun t => F t (k+2) j := funext (fun t => tail t j hj hk)
    unfold R speed
    rw [lift_hi _ _ hk,eq,a.vel s _ (by omega) le_rfl j]
    exact congrArg (fun z => (p s).conn z _) (tail s j hj hk)
  have rel := last_jump a s H R lowerF lowerV first0 zero ft vt
  rw [(a.test s).mixed] at rel
  have hc := (p s).hc
  have hx := (p s).hx
  apply (div_eq_iff (by positivity : ((k:ℝ)+2)*((k:ℝ)+1)*(p s).c*(p s).x^2 ≠ 0)).mpr
  rw [mul_comm]
  exact rel

end QSR.Integration.Ord.Lead.Perm.Body.Step
