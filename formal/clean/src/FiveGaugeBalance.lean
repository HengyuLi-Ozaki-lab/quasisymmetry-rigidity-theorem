import FiveGaugeCurl

/-! At degree five, subtracting the spin of the tangential increment
from the current exactly removes its contribution to the magnetic numerator.
The radial contraction gains 5χ and the longitudinal pairing is fixed. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
open QSR.Projection.Gauged

variable {p : AtPoint} {w : Data} {F V B : Jets}

theorem spin_jump (p : AtPoint) (F : Jets) (χ : ℕ → ℝ) (j : ℕ) :
    p.spin (shift tangent χ F) 5 j - p.spin F 5 j =
      tangent (turn p.c χ j) := by
  unfold AtPoint.spin turn
  split <;> norm_num [shift_hi,tangent,scale] <;> ring

theorem shifted_below (A : ℝ → Triple) (χ : ℕ → ℝ) (T : Jets)
    (out : ∀ i, i ≠ 0 → T 0 i = 0) : Below (shift A χ T) T 5 :=
  ⟨fun _ hn => shift_lo _ _ _ hn,fun i hi => out i hi⟩

theorem velocity_change (a : Test 3 p w F V B) (χ : ℕ → ℝ) (j : ℕ) :
    Change (shift (normal p) χ V) V 5 j eT (normal p (χ j)) :=
  ⟨shifted_below _ _ _ (fun i hi => a.outV 0 (by decide) i (Nat.pos_of_ne_zero hi)),
   a.base,by rw [shift_hi,add_sub_cancel_left]⟩

theorem num_change (a : Test 3 p w F V B) (χ : ℕ → ℝ) (j : ℕ) :
    Change (num p (changeData w p.c χ) (shift tangent χ F) (shift (normal p) χ V))
      (num p w F V) 5 j eT (normal p (χ j)) := by
  have fl : Below (changeData w p.c χ).flux w.flux 5 := by
    refine ⟨?_,(changeData w p.c χ).flux_out⟩
    intro n hn i
    exact if_neg hn.ne
  have vl := velocity_change a χ j
  have eq := conv_lower scale (by simp [scale]) (by simp [scale]) fl vl.toBelow
  have eq5 := conv_split scale (by simp [scale]) (by simp [scale]) (by decide) fl vl.toBelow j
  have base : num p w F V 0 0 = eT := by
    simp [num,conv,AtPoint.spin,scale,a.base,a.origin,w.flux_one,eT]
  have lo (n : ℕ) (hn : n < 5) (i : ℕ) :
      num p (changeData w p.c χ) (shift tangent χ F) (shift (normal p) χ V) n i =
        num p w F V n i := by
    simp only [num,Pi.add_apply,eq.same n hn,AtPoint.spin,shift_lo _ _ _ hn]
  refine ⟨⟨lo,?_⟩,(lo 0 (by decide) 0).trans base,?_⟩
  · intro i hi
    simp [num,eq.axis i hi,AtPoint.spin,shift,a.origin,scale,hi]
  · simp only [num,Pi.add_apply,add_sub_add_comm,spin_jump,eq5,vl.origin,
      (changeData w p.c χ).flux_one]
    rw [show (changeData w p.c χ).flux 5 j = w.flux 5 j - turn p.c χ j from rfl]
    ext <;> simp [shift_hi,eT,scale,tangent,normal]

theorem field_change (a : Test 3 p w F V B) (χ : ℕ → ℝ) (n : ℕ) (hn : n ≤ 5)
    (j : ℕ) (hj : j ≤ n) :
    conv scale (changeData w p.c χ).mass (shift (normal p) χ B) n j =
      num p (changeData w p.c χ) (shift tangent χ F) (shift (normal p) χ V) n j := by
  have m : Below (changeData w p.c χ).mass w.mass 5 :=
    ⟨fun _ _ _ => rfl,w.mass_out⟩
  have b := shifted_below (normal p) χ B
    (fun i hi => a.outB 0 (by decide) i (Nat.pos_of_ne_zero hi))
  have ch := num_change a χ j
  rcases hn.eq_or_lt with hz | lo
  · subst n
    have e := conv_split scale (by simp [scale]) (by simp [scale]) (by decide) m b j
    have one (v : Triple) : scale 1 v = v := by simp [scale]
    change conv scale w.mass (shift (normal p) χ B) 5 j - conv scale w.mass B 5 j =
      (scale (w.mass 5 j) _ - scale (w.mass 5 j) _) +
      (scale (w.mass 0 0) _ - scale (w.mass 0 0) _) at e
    rw [sub_self,zero_add,w.mass_one,one,one,shift_hi,add_sub_cancel_left,
      a.field 5 le_rfl j hj] at e
    exact sub_left_inj.mp (e.trans ch.top.symm)
  · have e := conv_lower scale (by simp [scale]) (by simp [scale]) m b
    exact (e.same n lo j).trans ((a.field n lo.le j hj).trans (ch.same n lo j).symm)

theorem radial_change (a : Test 3 p w F V B) (χ : ℕ → ℝ) (j : ℕ) (hj : j ≤ 5) :
    conv p.metric (num p (changeData w p.c χ) (shift tangent χ F) (shift (normal p) χ V))
      (radial (shift tangent χ F)) 5 j = (changeData w p.c χ).rad 5 j := by
  have rr : Change (radial (shift tangent χ F)) (radial F) 5 j 0 (tangent (5*χ j)) := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro n hn i
      rw [radial,radial,shift_lo _ _ _ hn]
    · intro i _
      simp [radial,scale]
    · simp [radial,scale]
    · simp [radial,shift_hi,scale,tangent,mul_add]
  have eq := metric_split p (by decide) (num_change a χ j) rr
  rw [a.radialEq j hj] at eq
  simp [AtPoint.metric,normal,eT,tangent] at eq
  change _ = w.rad 5 j + 5*χ j
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp eq

theorem pair_change (a : Test 3 p w F V B) (χ : ℕ → ℝ) (j : ℕ) (hj : j ≤ 5) :
    conv p.metric (num p (changeData w p.c χ) (shift tangent χ F) (shift (normal p) χ V))
      (shift (normal p) χ V) 5 j = (changeData w p.c χ).pair 5 j := by
  have eq := metric_split p (by decide) (num_change a χ j) (velocity_change a χ j)
  rw [a.pairEq j hj] at eq
  simpa [AtPoint.metric,normal,eT,sub_eq_zero] using eq

end QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
