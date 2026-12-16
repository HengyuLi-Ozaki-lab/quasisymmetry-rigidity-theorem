import PairGw

namespace QSR.Paper.Shortcuts
open QSR.Integration.Ord.AxisField.Lower.HarmonicGw
set_option maxHeartbeats 4000000

/-- The sum of the same two rows fixes a conic. On it the second
    equation is a positive square plus a strictly positive fourth power. -/
theorem special (T J L : ℝ) (tp : 1<T) (jp : 0<1+2*J) (jn : J≠0)
    (ha : fastA (-1/2) T J L=0) (hb : fastB (-1/2) T J L=0) : False := by
  let u := (L-4*T-(8*T-6)*J)/(2*J)
  have hl : L = 4*T+(8*T-6+2*u)*J := by
    unfold u
    field_simp
    ring
  rw [hl] at ha hb
  unfold fastA at ha
  unfold fastB at hb
  have e : 4*J^2*(u^2+4*T-5) = 0 := by linear_combination ha + hb
  have eq := (mul_eq_zero.mp e).resolve_left (by positivity)
  have t : T=(5-u^2)/4 := by linarith
  have ne : u-1≠0 := by
    intro h
    have one : u=1 := by linarith
    rw [one] at eq
    linarith
  have pos : 0 < (2*T-1)*(1+2*J)*(8*T-6+2*u)^2 + (u-1)^4 := by
    have h : 0 < 2*T-1 := by linarith
    positivity
  have f : J*((2*T-1)*(1+2*J)*(8*T-6+2*u)^2 + (u-1)^4) = 0 := by
    rw [t] at hb ⊢
    linear_combination 2*hb
  exact (mul_ne_zero jn pos.ne') f

#print axioms QSR.Paper.Shortcuts.special
end QSR.Paper.Shortcuts
