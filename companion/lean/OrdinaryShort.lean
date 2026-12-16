import PairGw

namespace QSR.Paper.Shortcuts

open QSR.Integration.Ord.AxisField.Lower.HarmonicGw
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- A definite quadratic pencil in the two remaining real unknowns. -/
private def squares (x y z : ℝ) : ℝ :=
  12*(y-3*z-x)^2 + 4*(3*z+5*x)^2 + 80*x^2 +
  x*(12*(4*z-y+4*x)^2 + 3*(4*y-5*x)^2 + 1653*x^2) +
  x^2*(48*(y-2*x)^2 + 4416*x^2) + 3072*x^5

theorem gap (x J L : ℝ) (hx : 0 < x) :
    0 < fastA ((2*x+1)/(4*x+1)) (-x) J L -
        fastB ((2*x+1)/(4*x+1)) (-x) J L := by
  let y := 4*(2*x+1)*J
  let z := (4*x+1)*L/4
  have hp : 0 < squares x y z := by unfold squares; positivity
  have h : 3*(4*x+1)^2 * (fastA ((2*x+1)/(4*x+1)) (-x) J L -
      fastB ((2*x+1)/(4*x+1)) (-x) J L) = squares x y z := by
    have ne : 4*x+1 ≠ 0 := by positivity
    unfold fastA fastB squares y z
    field_simp
    ring
  rw [← h] at hp
  exact pos_of_mul_pos_right hp (by positivity)

/-- Same hypotheses and conclusion as HarmonicGw.ordinary. -/
theorem ordinary (E T J L : ℝ) (nt : T < 0)
    (e : (4*T-1)*E-(2*T-1)=0)
    (ha : fastA E T J L=0) (hb : fastB E T J L=0) : False := by
  have p := gap (-T) J L (by linarith)
  have q : (2*(-T)+1)/(4*(-T)+1)=E := by
    apply (div_eq_iff (show 4*(-T)+1≠0 by linarith)).mpr
    linear_combination e
  rw [q, neg_neg, ha, hb, sub_self] at p
  exact lt_irrefl _ p

#print axioms QSR.Paper.Shortcuts.gap
#print axioms QSR.Paper.Shortcuts.ordinary
end QSR.Paper.Shortcuts
