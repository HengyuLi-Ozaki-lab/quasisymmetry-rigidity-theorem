import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace QSRPaper
open Polynomial

/-- An oscillator meets each interior value in two directions. Once the
Laurent denominator has been cleared, this separates the two components. -/
theorem oppositeValues {K : Type*} [Field K] [CharZero K]
    (S : Set K) (hs : S.Infinite) (p q : K[X])
    (h : ∀ u ∈ S, ∃ v : K, v ≠ 0 ∧
        p.eval u + v * q.eval u = 0 ∧ p.eval u - v * q.eval u = 0) :
    p = 0 ∧ q = 0 := by
  have hh : ∀ u ∈ S, p.eval u = 0 ∧ q.eval u = 0 := by
    intro u hu
    obtain ⟨v,hv,hp,hq⟩ := h u hu
    constructor
    · linear_combination (1/2) * hp + (1/2) * hq
    · apply mul_left_cancel₀ hv
      linear_combination (1/2) * hp - (1/2) * hq
  exact ⟨p.eq_zero_of_infinite_isRoot (hs.mono fun u hu => (hh u hu).1),
         q.eq_zero_of_infinite_isRoot (hs.mono fun u hu => (hh u hu).2)⟩

/-- Profile contraction in the degree-four curl. The arguments p2,p3,c2,c3
are Taylor coefficients. -/
theorem fourthSource {R : Type*} [CommRing R]
    (m₂ m₄ f₄ P ψ p₁ p₂ p₃ c₁ c₂ c₃ : R) :
    -(m₄*p₁ + m₂*(2*p₂*ψ) + 3*p₃*ψ^2)
       - ((m₄+f₄)*c₁ + (m₂+P+c₁*ψ)*(2*c₂*ψ) + 3*c₃*ψ^2) =
    (-(p₁+c₁))*m₄ - c₁*f₄ - (2*(p₂+c₂))*m₂*ψ
       - 2*c₂*P*ψ - (2*c₁*c₂ + 3*(p₃+c₃))*ψ^2 := by ring

/-- Both multipliers of the fourth-order equation are used, including at t=0. -/
theorem fourthPair {K : Type*} [Field K] [CharZero K] (L c t F : K)
    (hc : c ≠ 0) (h : t^2 * F = 0) (g : (L*t^2-5*c^2)*F = 0) :
    F = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  linear_combination (L/5)*h - (1/5)*g

/-- All factors removed in the two elimination steps are nonzero on the
physical range. This also verifies the change back to L. -/
theorem shapeRange (L c : ℝ) (hc : 0 < c) (hl : 2*c < L) :
    let h := 1 - 4*c^2/L^2
    let x := c^2/L
    0 < h ∧ h < 1 ∧ 0 < x ∧ 0 < h+3*x ∧ h ≠ 2 ∧ L*(1-h) = 4*x := by
  have Lp : 0 < L := by linarith
  have p : 0 < 4*c^2/L^2 := by positivity
  have lt : 4*c^2/L^2 < 1 := by
    rw [div_lt_iff₀ (sq_pos_of_pos Lp)]
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < L+2*c by positivity)]
  have xp : 0 < c^2/L := by positivity
  dsimp only
  refine ⟨by linarith, by linarith, xp, by linarith, by linarith, ?_⟩
  field_simp
  ring
end QSRPaper
#print axioms QSRPaper.oppositeValues
#print axioms QSRPaper.fourthSource
#print axioms QSRPaper.fourthPair
#print axioms QSRPaper.shapeRange
