import PinOrientation

/-! Equations in physical parameters and in normalized parameters. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm
open QSR.Target QSR.LocalJet

def defect (c : Coeff) (E : ℝ) :=
  2*c.a*c.K + 2*E*c.p 0 - c.b*E*c.l + c.a*c.b*c.l^2 - 6*c.a*c.l

set_option maxHeartbeats 600000 in
theorem decompose (c : Coeff) (k d : ℝ) (ha : c.a ≠ 0) :
    2*c.a^2 * rawR c k d =
      -c.a * defect c (en c k d) +
      2*(c.b*c.p 2-c.a*(c.p 0-2))*(en c k d-3*k^2*c.a*c.b) -
      6*c.p 1*k*d*c.a*c.b := by
  unfold rawR defect
  field_simp
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar}

def Normal (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  p1hat m r = 0 ∧ p2hat m r = Pivot.c m ^ 2 * (p0hat m r-2) ∧
  Khat m r = Pivot.M m*p0hat m r/Pivot.c m +
    Pivot.M m*Pivot.t₀ m/Pivot.c m^2 + 2*Pivot.t₀ m^2/Pivot.c m + 6*Pivot.t₀ m

def Entry (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  r.p₂ 1 = 0 ∧ m.b*r.p₂ 2 = m.a*(r.p₂ 0-2) ∧
  2*m.a*r.K₀ = -2*Pivot.energy m 0*r.p₂ 0 + m.b*Pivot.energy m 0*m.lam -
    m.a*m.b*m.lam^2 + 6*m.a*m.lam

theorem orient_ne (m : Mark Ω B Ψ) : Pivot.orient m ≠ 0 := by
  have s := (Pivot.scale_data m).1
  exact fun z => by simp [z] at s

variable {m : Mark Ω B Ψ} {r : Remaining}
theorem raw_coeffs (n : Normal m r) :
    r.p₂ 1 = 0 ∧ m.b*r.p₂ 2 = m.a*(r.p₂ 0-2) := by
  obtain ⟨h₁,h₂,_⟩ := n
  have hf := (Pivot.scale_pos m).ne'
  constructor
  · unfold p1hat at h₁
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h₁).resolve_right
      (pow_ne_zero 2 hf))).resolve_left (orient_ne m)
  · unfold p2hat p0hat Pivot.c at h₂
    rw [div_pow,sq_abs] at h₂
    have h : Pivot.f m ^ 2 * r.p₂ 2 = m.a ^ 2 * (r.p₂ 0-2) := by
      calc
        _ = Pivot.f m ^ 6 * (r.p₂ 2 / Pivot.f m ^ 4) := by field_simp; ring
        _ = _ := by rw [h₂]; field_simp; ring
    rw [Pivot.scale_sq] at h
    apply mul_left_cancel₀ m.a_ne
    linear_combination h

end QSR.Integration.Ord.Lead.Perm
