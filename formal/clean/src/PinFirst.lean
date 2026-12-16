import PinRate
import PinConditions

/-! The entry test for the permanent branch, now derived from the actual R. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm
open QSR.Target QSR.LocalJet

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (pin : Pivot.PinneyCase m)
include h pin

theorem normalized_R (r : Remaining) (s : ℝ) :
    R m r (s / Pivot.f m) = Pivot.orient m * Pivot.f m *
      Pivot.reducedR (Khat m r) (p0hat m r) (p1hat m r) (p2hat m r)
        (Pivot.M m) (Pivot.c m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) :=
  (raw_row h pin r _).trans (raw_scale h pin r s)

theorem normal_of_R (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) {r : Remaining} (zero : R m r = 0) :
    Normal m r := by
  apply Pivot.entry h ho he hq pin.singular
  intro s
  have eq := (normalized_R h pin r s).symm.trans (congrFun zero _)
  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (orient_ne m) (Pivot.scale_pos m).ne')

theorem coefficients (r : Remaining) (s : ℝ)
    (h₁ : r.p₂ 1 = 0) (h₂ : m.b*r.p₂ 2 = m.a*(r.p₂ 0-2)) :
    2*m.a^2*R m r s = -m.a*defect (par m r) (Pivot.energy m 0) := by
  rw [raw_row h pin r s,← Pivot.conserved h pin.singular s]
  have de := decompose (par m r) (Pivot.k m s) (deriv (Pivot.k m) s) m.a_ne
  have z : (par m r).b * (par m r).p 2 - (par m r).a * ((par m r).p 0-2) = 0 :=
    sub_eq_zero.mpr h₂
  rw [z,show (par m r).p 1 = 0 from h₁] at de
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at de
  exact de

theorem entry_iff (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (r : Remaining) : R m r = 0 ↔ Entry m r := by
  constructor
  · intro zero
    obtain ⟨h₁,h₂⟩ := raw_coeffs (normal_of_R h pin ho he hq zero)
    refine ⟨h₁,h₂,?_⟩
    have de := coefficients h pin r 0 h₁ h₂
    rw [zero,Pi.zero_apply,mul_zero] at de
    have e := (mul_eq_zero.mp de.symm).resolve_left (neg_ne_zero.mpr m.a_ne)
    simp only [defect,par] at e
    linear_combination e
  · rintro ⟨h₁,h₂,hK⟩
    have z : defect (par m r) (Pivot.energy m 0) = 0 := by
      simp only [defect,par]
      linear_combination hK
    funext s
    have de := coefficients h pin r s h₁ h₂
    rw [z,mul_zero] at de
    exact (mul_eq_zero.mp de).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 m.a_ne))

end QSR.Integration.Ord.Lead.Perm
