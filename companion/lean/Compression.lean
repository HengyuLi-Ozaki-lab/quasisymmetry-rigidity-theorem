import Mathlib.Tactic

/- Scalar part of the signed estimate. g, r, v, t are norms.
   p measures the signed coercive pairing and q the integrated cross term.
   No field equation, measure theory or regularity is postulated here. -/
namespace QSRPaper
theorem signedEstimate (d c m H g r v t p q : ℝ)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (hH : 0 ≤ H) (ht : 0 ≤ t)
    (lower : d*g^2 ≤ p) (cross : p-q ≤ c*r*g) (paired : q ≤ v*t)
    (hit : v ≤ (2*H)*g) (transport : t ≤ m*r) :
    d*g ≤ (c+2*H*m)*r := by
  rcases hg.eq_or_lt with zero|pos
  · rw [← zero, mul_zero]
    positivity
  have bound := mul_le_mul hit transport ht (by positivity)
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [lower, cross, paired, bound]

theorem twoEnergies {E c a U l P C D L : ℝ} (hc : c ≠ 0)
    (h1 : E + c*a*U - l*P = C) (h2 : E + c*P^2 - L*P = D) :
    P^2 - a*U - ((L-l)/c)*P = (D-C)/c := by
  field_simp
  nlinarith only [h1,h2]

end QSRPaper
#print axioms QSRPaper.signedEstimate
#print axioms QSRPaper.twoEnergies
