import Mathlib.Tactic

namespace QSRPaper
/- The Schur complement after the nine triangular pivots in case 3. -/
theorem radialFour {F : Type*} [Field F] [CharZero F] (d q C E : F)
    (g0 : (44) * d + (-20) * q + (8) * C + (28) * E = 0)
    (g1 : (-32) * d + (4) * q + (2) * C + (16) * E = 0)
    (g2 : (-18) * d + (30) * q + (-14) * C + (-64) * E = 0)
    (g3 : (200) * d + (-102) * q + (37) * C + (134) * E = 0)
    : d = 0 ∧ q = 0 ∧ C = 0 ∧ E = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-79/8) * g0 + (55/8) * g1 + (21/4) * g2 + (15/4) * g3
  · linear_combination (-99/8) * g0 + (71/8) * g1 + (27/4) * g2 + (19/4) * g3
  · linear_combination (1745/12) * g0 + (-1199/12) * g1 + (-457/6) * g2 + (-329/6) * g3
  · linear_combination (-209/6) * g0 + (289/12) * g1 + (55/3) * g2 + (79/6) * g3
end QSRPaper
#print axioms QSRPaper.radialFour
