import StepLift

/-! Direct recovery of the two leading components at every degree d ≥ 2.
The first projection does not use any degree-d velocity coefficients.
The second uses only the derivative of the recovered tangential component. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data} {F V B : ℝ → Jets}

private theorem strict_below (a : Trial k p w F V B) (s : ℝ) {G W : Jets}
    (g : ∀ n, n < k+2 → ∀ i, G n i = F s n i)
    (h : ∀ n, n < k+2 → ∀ i, W n i = V s n i) :
    Below (V s) W (k+2) ∧
    Below (num (p s) w (F s) (V s)) (num (p s) w G W) (k+2) := by
  have v : Below (V s) W (k+2) :=
    ⟨fun n hn i => (h n hn i).symm,fun i hi =>
      (a.test s).outV 0 (by omega) i (Nat.pos_of_ne_zero hi)⟩
  have N := conv_lower scale (by simp [scale]) (by simp [scale])
    (fixed_flux (w:=w) (k:=k)) v
  refine ⟨v,?_,?_⟩
  · intro n hn i
    simp only [num,Pi.add_apply,N.same n hn,AtPoint.spin,g n hn]
  · intro i hi
    simp [num,N.axis _ hi,AtPoint.spin,(a.test s).origin,scale,hi]

theorem recover_t (a : Trial k p w F V B) (s : ℝ) (j : ℕ) (hj : j ≤ k+2) :
    tan k (p s) w (F s) (V s) j = (F s (k+2) j).1 := by
  have N := (strict_below a s (G:=clip k (F s)) (W:=clip k (V s))
    (fun _ hn => clip_lo _ hn) (fun _ hn => clip_lo _ hn)).2
  have r : Below (radial (F s)) (radial (clip k (F s))) (k+2) := by
    refine ⟨fun n hn i => ?_,fun i _ => ?_⟩
    · rw [radial,radial,clip_lo _ hn]
    · simp [radial,scale]
  have d := conv_split (p s).metric (by simp [AtPoint.metric]) (by simp [AtPoint.metric])
    (by omega) N r j
  rw [(a.test s).radialEq j hj,num_axis a s] at d
  unfold tan
  apply (div_eq_iff (show (k:ℝ)+2 ≠ 0 by positivity)).mpr
  rw [d]
  simp [radial,scale,AtPoint.metric,eT,clip,mul_comm]

private theorem tangent_jump (a : Trial k p w F V B) (s : ℝ) (j : ℕ) (hj : j ≤ k+2) :
    (speed k p V (tOnly k p w F V) s (k+2) j).1 =
      (V s (k+2) j).1 + (F s (k+2) j).2.1 := by
  let T := tOnly k p w F V
  have eq (t : ℝ) : T t j = ((F t (k+2) j).1,0,0) := by
    unfold T tOnly
    rw [recover_t a t j hj]
  have d := a.diff s (k+2) (by omega) le_rfl j
  have r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s d.hasDerivAt
  have dt : HasDerivAt (fun t => T t j)
      ((deriv (fun t => F t (k+2) j) s).1,0,0) s := by
    rw [funext eq]
    exact r.prodMk (hasDerivAt_const _ ((0,0):ℝ × ℝ))
  change (lift k (V s) (fun i => (p s).conn (T s i) (deriv (fun t => T t i) s)) (k+2) j).1 = _
  rw [lift_hi _ _ hj,dt.deriv,eq s,a.vel s (k+2) (by omega) le_rfl]
  simp [AtPoint.conn]

theorem recover_u (a : Trial k p w F V B) (s : ℝ) (j : ℕ) (hj : j ≤ k+2) :
    first k p w F V s j = (F s (k+2) j).2.1 := by
  let P := tOnly k p w F V
  let H := lift k (F s) (P s)
  let R := speed k p V P s
  obtain ⟨v,N⟩ := strict_below a s (G:=H) (W:=R)
    (fun _ hn => lift_lo _ _ hn) (fun _ hn => lift_lo _ _ hn)
  have t (i : ℕ) : (H (k+2) i).1 = (F s (k+2) i).1 := by
    by_cases h : i ≤ k+2
    · rw [show H (k+2) i = P s i from lift_hi _ _ h]
      exact recover_t a s i h
    · simp [H,lift,h,(a.test s).outF _ le_rfl i (by omega)]
  have spin : ((p s).spin H (k+2) j).1 = ((p s).spin (F s) (k+2) j).1 := by
    unfold AtPoint.spin
    split <;> simp [scale,t]
  have scale1 (z : Triple) : scale 1 z = z := by simp [scale]
  have c := conv_split scale (by simp [scale]) (by simp [scale])
    (by omega) (fixed_flux (w:=w) (k:=k)) v j
  simp only [sub_self,zero_add,w.flux_one,scale1] at c
  have d : (num (p s) w (F s) (V s) (k+2) j).1 - (num (p s) w H R (k+2) j).1 =
      (V s (k+2) j).1 - (R (k+2) j).1 := by
    have e := congrArg Prod.fst c
    simp only [Prod.fst_sub] at e
    simp only [num,Pi.add_apply,Prod.fst_add,spin,add_sub_add_right_eq_sub,e]
  have e := conv_split (p s).metric (by simp [AtPoint.metric]) (by simp [AtPoint.metric])
    (by omega) N v j
  rw [(a.test s).pairEq j hj,num_axis a s,(a.test s).base] at e
  simp [AtPoint.metric,eT] at e
  have dr : (R (k+2) j).1 = (V s (k+2) j).1 + (F s (k+2) j).2.1 :=
    tangent_jump a s j hj
  change (conv (p s).metric (num (p s) w H R) R (k+2) j - w.pair (k+2) j)/2 = _
  linarith only [d,e,dr]

end QSR.Integration.Ord.Lead.Perm.Body.Step
