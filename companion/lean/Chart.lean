import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

namespace QSRPaper
variable {F : Type*} [Field F]

/-- A quadratic with unit leading coefficient bounds its last unknown.
No real ordering or residue characteristic assumption is used. -/
theorem quadraticBound (R : ValuationSubring F) (a b c q : F)
    (ha : a ≠ 0) (hi : a⁻¹ ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (eqn : a*q^2 + b*q + c = 0) : q ∈ R := by
  rcases R.mem_or_inv_mem q with h|h
  · exact h
  by_cases he : q = 0
  · exact he.symm ▸ R.zero_mem
  have hv : q = -(a⁻¹ * (b + c*q⁻¹)) := by
    apply mul_left_cancel₀ (mul_ne_zero ha he)
    rw [mul_neg, ← mul_assoc, mul_comm a q, mul_assoc q a a⁻¹, mul_inv_cancel₀ ha, mul_one]
    linear_combination eqn + c * (mul_inv_cancel₀ he)
  rw [hv]
  exact neg_mem (mul_mem hi (add_mem hb (mul_mem hc h)))

/-- The chosen place has a pole of TX whose order dominates Z.
The choice of a transcendence basis and extension of the place are separate. -/
theorem radialPole (R : ValuationSubring F) (k u z X : F) (m : ℕ)
    (hk : 1 < R.valuation k) (hu : R.valuation u = 1)
    (hz : R.valuation z ≤ R.valuation k ^ m)
    (hx : X = k^(m+3)*u) :
    1 < R.valuation (X / k^2) ∧ R.valuation (z / (X / k^2)) < 1 := by
  have pos : 0 < R.valuation k := lt_trans zero_lt_one hk
  have hv : R.valuation (X / k^2) = R.valuation k ^ (m+1) := by
    rw [hx, map_div₀, map_mul, map_pow, map_pow, hu, mul_one,
        show m+3 = (m+1)+2 by omega, pow_add, mul_div_cancel_right₀ _ (pow_pos pos 2).ne']
  rw [map_div₀ R.valuation z, hv, div_lt_iff₀ (pow_pos pos _), one_mul]
  exact ⟨one_lt_pow₀ hk (Nat.succ_ne_zero m),lt_of_le_of_lt hz (pow_lt_pow_right₀ hk (by omega))⟩

variable [CharZero F]

/-- At the final acceleration direction the two predicted normal velocities
cannot agree. Only units of the first-jet field are cleared. -/
theorem fibreDefect (N a s k z : F) (hn : N ≠ 0) (ha : a ≠ 0)
    (hs : s ≠ 0) (hk : k ≠ 0) (hz : z ≠ 0) :
    (4*N^2*a*s^3/(k^2*z)) * (3*a*s/(8*k^2*z) - s*(45*a/(128*k^2*z))) ≠ 0 := by
  have hd : 3*a*s/(8*k^2*z) - s*(45*a/(128*k^2*z)) = 3*a*s/(128*k^2*z) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hd]
  simp [ha,hs,hk,hz,hn]

/-- The two residual equations after q = 2p + 2i, p = it, d = 1. -/
theorem radialDirection (t : F)
    (h : (t+1)*(t^3-t^2-17*t+49) = 0)
    (g : (t+1)^2*(13*t^2-2*t-83) = 0) : t = -1 := by
  linear_combination ((5941*t^2+22694*t+54221)/2397952)*h +
    ((-457*t^2-902*t+3119)/2397952)*g

/-- First variation of the differentiated planar cancellation in the radial chart. -/
theorem radialDerivative (i v q f r z e : F) (hi : i^2 = -1)
    (hv : v = -3*e/4 - q/2) (hf : f = i*q + 5*i*e/2)
    (hr : r = -7*i*e/2) (hz : z = e/2)
    (hd : -36*v-5*i*f-23*q-100*z+403*i*r/3-1370*e/3 = 0) : e = 0 := by
  rw [hv, hf, hr, hz] at hd
  linear_combination (1/3)*hd + (5*q/3+1448*e/9)*hi

/-- In the finite chart the remaining four rows have determinant -96. -/
theorem chartFour (d q C E : F)
    (g0 : 44*d - 10*q + 8*C + 48*E = 0)
    (g1 : -120*d + 22*q - 14*C - 84*E = 0)
    (g2 : 286*d - 33*q + 10*C + 50*E = 0)
    (g3 : -384*d - 47*q + 89*C + 608*E = 0) :
    d = 0 ∧ q = 0 ∧ C = 0 ∧ E = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (409/8)*g0 + (583/8)*g1 + (111/4)*g2 + (15/4)*g3
  · linear_combination (5867/12)*g0 + (8359/12)*g1 + (1591/6)*g2 + (215/6)*g3
  · linear_combination (-8915/12)*g0 - (12751/12)*g1 - (2431/6)*g2 - (329/6)*g3
  · linear_combination (1073/6)*g0 + (3065/12)*g1 + (292/3)*g2 + (79/6)*g3

end QSRPaper
#print axioms QSRPaper.quadraticBound
#print axioms QSRPaper.radialDirection
#print axioms QSRPaper.radialDerivative
#print axioms QSRPaper.chartFour
#print axioms QSRPaper.radialPole
#print axioms QSRPaper.fibreDefect
