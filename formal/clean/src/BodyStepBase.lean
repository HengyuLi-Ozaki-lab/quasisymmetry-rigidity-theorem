import BodyStep

/-! The field numerator in degree k+2. Only the constant flux coefficient
enters a difference if the positions agree at all lower degrees. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data}
    {F V B X W G : ℝ → Jets}
variable (a : Trial k p w F V B) (b : Trial k p w X W G)
    (low : ∀ s n, n ≤ k+1 → ∀ j, F s n j = X s n j)

theorem fixed_flux : Below w.flux w.flux (k+2) :=
  ⟨fun _ _ _ => rfl,w.flux_out⟩

theorem flux_axis : w.flux 0 0 = 1 := w.flux_one

include a in
theorem num_axis (s : ℝ) : num (p s) w (F s) (V s) 0 0 = eT := by
  simp [num,conv,w.flux_one,AtPoint.spin,(a.test s).origin,(a.test s).base,scale,eT]

include a b low

theorem compare_vel (s : ℝ) : Below (V s) (W s) (k+2) := by
  refine ⟨?_,fun j hj => (a.test s).outV _ (by omega) j (Nat.pos_of_ne_zero hj)⟩
  intro n hn j
  by_cases z : n = 0
  · subst n
    by_cases k : j = 0
    · subst j
      exact (a.test s).base.trans (b.test s).base.symm
    · rw [(a.test s).outV _ (by omega) _ (Nat.pos_of_ne_zero k),
        (b.test s).outV _ (by omega) _ (Nat.pos_of_ne_zero k)]
  have e (t : ℝ) := low t n (by omega) j
  rw [a.vel _ _ (by omega) (by omega),b.vel _ _ (by omega) (by omega),e s,
    show (fun t => F t n j) = fun t => X t n j from funext e]

theorem compare_num (s : ℝ) :
    Below (num (p s) w (F s) (V s)) (num (p s) w (X s) (W s)) (k+2) := by
  have v := compare_vel a b low s
  have r := conv_lower scale (by simp [scale]) (by simp [scale])
    (fixed_flux (w:=w) (k:=k)) v
  constructor
  · intro n hn j
    simp only [num,Pi.add_apply,r.same n hn,AtPoint.spin,low s n (by omega)]
  · intro j hj
    simp [num,r.axis j hj,AtPoint.spin,(a.test s).origin,scale,hj]

theorem num_delta (s : ℝ) (j : ℕ) :
    num (p s) w (F s) (V s) (k+2) j - num (p s) w (X s) (W s) (k+2) j =
    V s (k+2) j - W s (k+2) j + ((p s).spin (F s) (k+2) j - (p s).spin (X s) (k+2) j) := by
  have d := conv_split scale (by simp [scale]) (by simp [scale]) (by omega : 0 < (k+2))
    (fixed_flux (w:=w) (k:=k)) (compare_vel a b low s) j
  have one (z : Triple) : scale 1 z = z := by simp [scale]
  simp only [sub_self,zero_add,w.flux_one,one] at d
  simp only [num,Pi.add_apply]
  rw [← d]
  abel

end QSR.Integration.Ord.Lead.Perm.Body.Step
