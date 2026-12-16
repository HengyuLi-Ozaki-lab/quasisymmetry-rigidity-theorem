import FifthRows
import FifthSeparate

/-! Separation of the measured five numerators on a full conic. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Target QSR.LocalJet

def row (c M t : ℝ) (z : High) (e : Extra) (u v : ℝ) (j : ℕ) : ℝ :=
  cleared (L c M t z e j) (N c M t z e j) u v

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem extract (pin : Pivot.PinneyCase m) (z : High) (e : Extra)
    (h : ∀ s j, j ≤ 4 →
      row (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z e (Pivot.X m s) (Pivot.Y m s) j = 0) :
    Five (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z := by
  have a (j) (hj : j ≤ 4) := separate pin
    (L (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z e j)
    (N (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z e j) (fun s => h s j hj)
  have h7 := (a 0 (by decide)).1 3 (by decide)
  have h8 := (a 4 le_rfl).1 5 (by decide)
  have h9 := (a 2 (by decide)).1 5 (by decide)
  have h10 := (a 3 (by decide)).2 5 (by decide)
  have h11 := (a 4 le_rfl).1 6 (by decide)
  rw [L_num7] at h7
  rw [L_num8] at h8
  rw [L_num9] at h9
  rw [N_num10] at h10
  rw [L_num11] at h11
  obtain ⟨hc,hm⟩ := pin.signs
  have hM : 0 < Pivot.M m := lt_trans (by positivity) hm
  exact ⟨e.partialFree,(div_eq_zero_iff.mp h7).resolve_right (by positivity),
    (div_eq_zero_iff.mp h8).resolve_right (by positivity),
    (div_eq_zero_iff.mp h9).resolve_right (by positivity),
    (div_eq_zero_iff.mp h10).resolve_right (by positivity),
    (div_eq_zero_iff.mp h11).resolve_right (by positivity)⟩

theorem exclude (pin : Pivot.PinneyCase m) (z : High) (e : Extra)
    (seven : Seven (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z)
    (h : ∀ s j, j ≤ 4 →
      row (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z e (Pivot.X m s) (Pivot.Y m s) j = 0) :
    False := by
  obtain ⟨q,k⟩ := together seven (extract pin z e h)
  exact PinCert.no_modes pin.signs.1 pin.signs.2 k

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
