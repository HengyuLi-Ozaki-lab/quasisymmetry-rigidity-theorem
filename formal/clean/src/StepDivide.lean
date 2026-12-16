import StepLift

/-! Unit density turns the magnetic equation at the current degree
into subtraction of a convolution on the strict lower jet. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data} {F V B : ℝ → Jets}

-- Keep the two lower-jet comparisons in parallel with divide_exact.
-- The angular operator itself uses the current degree alone.
set_option linter.unusedVariables false in
theorem divide_delta (a : Trial k p w F V B) (s : ℝ) (H R : Jets)
    (hf : ∀ n, n < k+2 → ∀ i, H n i = F s n i)
    (hv : ∀ n, n < k+2 → ∀ i, R n i = V s n i) (j : ℕ) (hj : j ≤ k+2) :
    B s (k+2) j - divide k (p s) w (B s) H R (k+2) j =
      V s (k+2) j - R (k+2) j +
      ((p s).spin (F s) (k+2) j - (p s).spin H (k+2) j) := by
  have bs : Below (B s) (clip k (B s)) (k+2) :=
    ⟨fun _ hn i => (clip_lo (B s) hn i).symm,
      fun i hi => (a.test s).outB 0 (by omega) i (Nat.pos_of_ne_zero hi)⟩
  have vs : Below (V s) R (k+2) :=
    ⟨fun n hn i => (hv n hn i).symm,
      fun i hi => (a.test s).outV 0 (by omega) i (Nat.pos_of_ne_zero hi)⟩
  have left := conv_split scale (by simp [scale]) (by simp [scale]) (by omega : 0 < k+2)
    (mixed_mass_below (w:=w) _) bs j
  have right := conv_split scale (by simp [scale]) (by simp [scale]) (by omega : 0 < k+2)
    (fixed_flux (w:=w)) vs j
  have one (z : Triple) : scale 1 z = z := by simp [scale]
  have cz : clip k (B s) (k+2) j = 0 := by simp [clip]
  simp only [sub_self,zero_add,w.mass_one,one,cz,sub_zero,
    (a.test s).field _ le_rfl j hj] at left
  simp only [sub_self,zero_add,w.flux_one,one] at right
  rw [divide,lift_hi _ _ hj,← left,← right]
  simp only [num,Pi.add_apply]
  abel

theorem divide_exact (a : Trial k p w F V B) (s : ℝ) (H R : Jets)
    (hf : ∀ n, n ≤ k+2 → ∀ i, H n i = F s n i)
    (hv : ∀ n, n ≤ k+2 → ∀ i, R n i = V s n i)
    (n : ℕ) (hn : n ≤ k+2) (j : ℕ) :
    divide k (p s) w (B s) H R n j = B s n j := by
  rcases lt_or_eq_of_le hn with lt | rfl
  · exact lift_lo _ _ lt j
  by_cases hj : j ≤ k+2
  · have d := divide_delta a s H R (fun i hi => hf i hi.le) (fun i hi => hv i hi.le) j hj
    simp only [AtPoint.spin,hf _ le_rfl,hv _ le_rfl,sub_self,add_zero] at d
    exact (sub_eq_zero.mp d).symm
  · simp [divide,lift,hj,(a.test s).outB _ le_rfl j (by omega)]

end QSR.Integration.Ord.Lead.Perm.Body.Step
