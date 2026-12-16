import FiveGaugeBalance

/-! Arbitrary choice of the fifth-degree radial row. The prescribed values
are independent of the axis parameter. The change preserves every fourth
curl slot and leaves all jets below degree five unchanged. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
open QSR.Projection.Gauged QSR.Target QSR.LocalJet

def position (χ : ℕ → ℝ) (F : ℝ → Jets) (s : ℝ) := shift tangent χ (F s)
def moving (p : ℝ → AtPoint) (χ : ℕ → ℝ) (V : ℝ → Jets) (s : ℝ) :=
  shift (normal (p s)) χ (V s)

variable {p : ℝ → AtPoint} {w : Data} {F V B : ℝ → Jets} {c : ℝ}

theorem transform (a : Trial 3 p w F V B) (lin : Linear w) (hc : ∀ s, (p s).c = c)
    (χ : ℕ → ℝ) (support : ∀ j, 5 < j → χ j = 0) :
    Trial 3 p (changeData w c χ) (position χ F) (moving p χ V) (moving p χ B) := by
  constructor
  · intro s
    have b := a.test s
    rw [← hc s]
    refine ⟨b.origin,b.left,b.right,b.base,
      shift_out tangent rfl χ support (F s) b.outF,
      shift_out (normal (p s)) (by simp [normal]) χ support (V s) b.outV,
      shift_out (normal (p s)) (by simp [normal]) χ support (B s) b.outB,
      field_change b χ, radial_change b χ, pair_change b χ,?_,?_⟩
    · exact fun j hj => (volume b χ j).trans (b.volumeEq j hj)
    · exact (curl_eq a lin χ s 1).trans b.mixed
  · intro s n hn top j
    by_cases eq : n = 5
    · subst n
      simp only [position,shift_hi]
      exact (a.diff s 5 hn top j).add_const _
    · simpa only [position,shift,if_neg eq] using a.diff s n hn top j
  · intro s n hn top j
    by_cases eq : n = 5
    · subst n
      simp only [moving,position,shift_hi,deriv_add_const,connection,a.vel s 5 hn top]
    · simp only [moving,position,shift,if_neg eq,a.vel s n hn top]

theorem retarget (a : Trial 3 p w F V B) (lin : Linear w) (hc : ∀ s, (p s).c = c)
    (desired : ℕ → ℝ) :
    let χ := correction w desired
    let u := changeData w c χ
    Trial 3 p u (position χ F) (moving p χ V) (moving p χ B) ∧
    (∀ j, j ≤ 5 → u.rad 5 j = desired j) ∧
    (∀ s j, curl 3 (p s) (position χ F s) (moving p χ B s) j = curl 3 (p s) (F s) (B s) j) ∧
    (∀ s n, n ≤ 4 → ∀ j, position χ F s n j = F s n j ∧
      moving p χ V s n j = V s n j ∧ moving p χ B s n j = B s n j) := by
  intro χ u
  have out : ∀ j, 5 < j → χ j = 0 := fun _ hj => if_neg (not_le.mpr hj)
  refine ⟨transform a lin hc χ out,target w c desired,curl_eq a lin χ,?_⟩
  intro s n hn j
  exact ⟨shift_lo _ _ _ (by omega) j,shift_lo _ _ _ (by omega) j,shift_lo _ _ _ (by omega) j⟩

theorem permanent {Ω : Set QSR.LocalJet.V} {H u : Target.Field} {Ψ : Scalar}
    {m : Mark Ω H Ψ} {h : Ready u m} {pin : Pivot.PinneyCase m}
    (a : Trial 3 (atTime h pin) w F V B) (lin : Linear w)
    (rot : ∀ s j, j ≤ 4 → curl 3 (atTime h pin s) (F s) (B s) j = w.rot 4 j)
    (desired : ℕ → ℝ) :
    let χ := correction w desired
    let d := changeData w (Pivot.c m) χ
    Trial 3 (atTime h pin) d (position χ F) (moving (atTime h pin) χ V)
      (moving (atTime h pin) χ B) ∧
    (∀ j, j ≤ 5 → d.rad 5 j = desired j) ∧
    ∀ s j, j ≤ 4 → curl 3 (atTime h pin s) (position χ F s)
      (moving (atTime h pin) χ B s) j = d.rot 4 j := by
  obtain ⟨t,r,e,_⟩ := retarget a lin (c:=Pivot.c m) (fun _ => rfl) desired
  exact ⟨t,r,fun s j hj => (e s j).trans (rot s j hj)⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
