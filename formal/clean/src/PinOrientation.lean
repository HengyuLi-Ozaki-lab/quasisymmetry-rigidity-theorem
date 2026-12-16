import PinScaleData

/-! Normalize the first residual on the permanent branch. The arclength
and orientation factors are kept separate until the final equality. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm
open QSR.Target QSR.LocalJet
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar}

def Khat (m : Mark Ω B Ψ) (r : Remaining) := Pivot.orient m * r.K₀ / Pivot.f m
def p0hat (_m : Mark Ω B Ψ) (r : Remaining) := r.p₂ 0
def p1hat (m : Mark Ω B Ψ) (r : Remaining) := Pivot.orient m * r.p₂ 1 / Pivot.f m ^ 2
def p2hat (m : Mark Ω B Ψ) (r : Remaining) := r.p₂ 2 / Pivot.f m ^ 4

set_option maxHeartbeats 1500000 in
theorem scale_identity (a b f σ K p0 p1 p2 E k d l : ℝ)
    (ha : a ≠ 0) (hf : f ≠ 0) (hs : σ^2 = 1) (hf2 : f^2 = a*b) :
    -K-2*E*p0/a+2*E/a+E*l*b/(2*a)+p2*(E-3*k^2*a*b)*b/a^2+
      3*l+3*k^2*b*p0-6*k^2*b-l^2*b/2-3*p1*k*d*b/a =
    σ*f * Pivot.reducedR (σ*K/f) p0 (σ*p1/f^2) (p2/f^4) (E/f^4)
      (-(σ*a/f^3)) (σ*l/(2*f)) (k^2/f^2) (k*d/f^3) := by
  have hb : b = f^2/a := by rw [hf2, mul_div_cancel_left₀ _ ha]
  rw [hb]
  unfold Pivot.reducedR
  have eq : p2/f^4 * (-(E/f^4)/(-(σ*a/f^3))^3 + 3*(k^2/f^2)/(-(σ*a/f^3))^3)
      = σ*p2*(E-3*k^2*f^2)*f/a^3 := by
    rw [← add_div]
    rcases sq_eq_one_iff.mp hs with h | h
    · rw [show (-(σ*a/f^3))^3 = -((σ*a/f^3)^3) by ring, div_neg, h]
      field_simp
      ring
    · rw [h]
      field_simp
      ring
  rw [eq]
  rcases sq_eq_one_iff.mp hs with h | h <;> rw [h] <;> field_simp <;> ring

variable {m : Mark Ω B Ψ}

theorem raw_scale (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (s : ℝ) :
    rawR (par m r) (Pivot.k m (s / Pivot.f m)) (deriv (Pivot.k m) (s / Pivot.f m)) =
    Pivot.orient m * Pivot.f m *
      Pivot.reducedR (Khat m r) (p0hat m r) (p1hat m r) (p2hat m r)
        (Pivot.M m) (Pivot.c m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) := by
  have cc : Pivot.c m = -(Pivot.orient m * m.a / Pivot.f m ^ 3) := by
    rw [(Pivot.scale_data m).2.1, neg_neg]
  rw [cc, Pivot.M, ← Pivot.conserved h pin.singular (s / Pivot.f m)]
  exact scale_identity m.a m.b (Pivot.f m) (Pivot.orient m) r.K₀ (r.p₂ 0) (r.p₂ 1)
    (r.p₂ 2) (Pivot.energy m (s / Pivot.f m)) (Pivot.k m (s / Pivot.f m))
    (deriv (Pivot.k m) (s / Pivot.f m)) m.lam (Pivot.a_ne m) (Pivot.scale_pos m).ne'
    (Pivot.scale_data m).1 (Pivot.scale_sq m)

end QSR.Integration.Ord.Lead.Perm
