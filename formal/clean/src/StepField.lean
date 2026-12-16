import BodyStepBase

/-! The unit constant term of the density determines the magnetic
coefficients recursively. Isolate the mixed slot at degree k+2 before
using the curl. The names cubic_* agree with the original degree-three
calculation, and all formulas below hold for every natural k. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data}
    {F V B X W G : ℝ → Jets}
variable (a : Trial k p w F V B) (b : Trial k p w X W G)
    (low : ∀ s n, n ≤ k+1 → ∀ j, F s n j = X s n j)

theorem mixed_mass_axis : w.mass 0 0 = 1 := w.mass_one

theorem mixed_mass_below (n : ℕ) : Below w.mass w.mass n :=
  ⟨fun _ _ _ => rfl,w.mass_out⟩

include a b in
theorem mass_cancel (s : ℝ) (n : ℕ) (hn : 0 < n) (hu : n ≤ k+2)
    (bl : ∀ m, m < n → ∀ j, B s m j = G s m j) (j : ℕ) (hj : j ≤ n) :
    B s n j - G s n j =
      num (p s) w (F s) (V s) n j - num (p s) w (X s) (W s) n j := by
  have bb : Below (B s) (G s) n :=
    ⟨bl,fun i hi => (a.test s).outB _ (by omega) _ (Nat.pos_of_ne_zero hi)⟩
  have e := conv_split scale (by simp [scale]) (by simp [scale]) hn
    (mixed_mass_below (w:=w) n) bb j
  have one (z : Triple) : scale 1 z = z := by simp [scale]
  simpa only [(a.test s).field n hu j hj,(b.test s).field n hu j hj,
    sub_self,zero_add,mixed_mass_axis,one] using e.symm

include a b low

theorem compare_B_low (s : ℝ) (n : ℕ) (hn : n ≤ k+1) :
    ∀ j, B s n j = G s n j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j
    by_cases hj : j ≤ n
    · have e := (compare_num a b low s).same n (by omega) j
      by_cases hz : n = 0
      · subst n
        have : j = 0 := by omega
        subst j
        rw [← (a.test s).field 0 (by omega) 0 le_rfl,← (b.test s).field 0 (by omega) 0 le_rfl] at e
        have one (z : Triple) : scale 1 z = z := by simp [scale]
        simpa [conv,mixed_mass_axis,one] using e
      · apply sub_eq_zero.mp
        rw [mass_cancel a b s n (by omega) (by omega)
          (fun m hm => ih m hm (by omega)) j hj,e,sub_self]
    · rw [(a.test s).outB n (by omega) j (by omega),(b.test s).outB n (by omega) j (by omega)]

theorem cubic_field_jump (s : ℝ) (j : ℕ) (hj : j ≤ k+2) :
    B s (k+2) j - G s (k+2) j = V s (k+2) j - W s (k+2) j + ((p s).spin (F s) (k+2) j - (p s).spin (X s) (k+2) j) := by
  rw [mass_cancel a b s (k+2) (by omega) le_rfl
    (fun m hm => compare_B_low a b low s m (by omega)) j hj, num_delta a b low]

omit low in
theorem cubic_velocity_eq (s : ℝ) (j : ℕ) (e : ∀ t, F t (k+2) j = X t (k+2) j) :
    V s (k+2) j = W s (k+2) j := by
  rw [a.vel s (k+2) (by omega) le_rfl j,b.vel s (k+2) (by omega) le_rfl j,e s,
    show (fun t => F t (k+2) j) = fun t => X t (k+2) j from funext e]

variable (tail : ∀ s j, 1 ≤ j → F s (k+2) j = X s (k+2) j)
include tail

theorem cubic_field_tail (s : ℝ) (j : ℕ) (hj : 2 ≤ j) :
    B s (k+2) j = G s (k+2) j := by
  by_cases he : j ≤ k+2
  · apply sub_eq_zero.mp
    rw [cubic_field_jump a b low s j he,cubic_velocity_eq a b s j
      (fun t => tail t j (by omega))]
    simp only [AtPoint.spin,tail s (j+1) (by omega),tail s (j-1) (by omega),
      sub_self,add_zero]
  · rw [(a.test s).outB _ le_rfl j (by omega),(b.test s).outB _ le_rfl j (by omega)]

theorem cubic_field_one (s : ℝ) :
    B s (k+2) 1 - G s (k+2) 1 = scale (((k:ℝ)+2)*(p s).c) (F s (k+2) 0 - X s (k+2) 0) := by
  rw [cubic_field_jump a b low s 1 (by omega),cubic_velocity_eq a b s 1
    (fun t => tail t 1 le_rfl)]
  norm_num [AtPoint.spin,tail s 2 (by decide), scale]
  exact ⟨by ring,by ring,by ring⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step
