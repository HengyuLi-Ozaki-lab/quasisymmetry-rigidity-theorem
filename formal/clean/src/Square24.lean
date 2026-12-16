import FlowData24

/-! Completing squares before integration. h is the positive factor in the
magnetic trajectory bound. The term δg+ve has exactly zero weighted integral. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet MeasureTheory Set
set_option maxHeartbeats 1600000

variable {d M σ c h b v z g e X : ℝ}

theorem signed_square (hd : 0 < d) (hh : 0 < h) (hs : σ = 1 ∨ σ = -1)
    (db : d ≤ σ*b) (amp : (z+b*g)^2 ≤ c*X^2) (de : e^2 ≤ M*X^2) :
    3*d^2*h*g^2 + (4*d*h*σ)*(z*g+v*e) ≤
      (4*h*c + 4*h^2*M)*X^2 + d^2*v^2 := by
  have a : 4*d*σ*(z+b*g)*g ≤ 4*c*X^2 + d^2*g^2 := by
    rcases hs with rfl|rfl
    · nlinarith only [amp,sq_nonneg (2*(z+b*g)-d*g)]
    · nlinarith only [amp,sq_nonneg (2*(z+b*g)+d*g)]
  have f : 4*d*h*σ*v*e ≤ d^2*v^2 + 4*h^2*M*X^2 := by
    have t := mul_le_mul_of_nonneg_left de (sq_nonneg h)
    rcases hs with rfl|rfl
    · nlinarith only [t,sq_nonneg (d*v-2*h*e)]
    · nlinarith only [t,sq_nonneg (d*v+2*h*e)]
  have r := mul_le_mul_of_nonneg_left db
    (show 0 ≤ 4*d*h*g^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left a hh.le,f,r]

theorem recover_square (hb : |b| ≤ M) (amp : (z+b*g)^2 ≤ c*X^2) :
    z^2 ≤ 2*c*X^2 + 2*M^2*g^2 := by
  have w := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at w
  nlinarith only [amp,mul_le_mul_of_nonneg_right w (sq_nonneg g),sq_nonneg (z+2*b*g)]

def factorG (d h c M : ℝ) := (4*h*c+4*h^2*M) / (2*d^2*h)

theorem close_square {G V U J : ℝ} (hd : 0 < d) (hh : 0 < h)
    (velocity : V ≤ h*G) (ibp : J = 0)
    (sq : 3*d^2*h*G + (4*d*h*σ)*J ≤ (4*h*c+4*h^2*M)*U + d^2*V) :
    G ≤ factorG d h c M * U := by
  rw [ibp] at sq
  rw [factorG,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [sq,mul_le_mul_of_nonneg_left velocity (sq_nonneg d)]

end QSR.DC.Rate
