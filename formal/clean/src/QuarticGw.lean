import OrbitGt
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000

noncomputable def invariantI (a b c d e : ℝ) := c^2 - 3*b*d + 12*a*e
noncomputable def invariantJ (a b c d e : ℝ) := 72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3
noncomputable def discriminant (a b c d e : ℝ) :=
  4*(invariantI a b c d e)^3 - (invariantJ a b c d e)^2

theorem no_zero_root (a b c d : ℝ) (na : a≠0) (p : 0<8*a*c-3*b^2)
    (q : 0<discriminant a b c d 0) : False := by
  have u : 0<3*a*c-b^2 := by linarith [sq_nonneg b]
  have id : a^2*discriminant a b c d 0 =
      -d^2*(4*(3*a*c-b^2)^3+(2*b^3-9*a*b*c+27*a^2*d)^2) := by
    unfold discriminant invariantI invariantJ
    ring
  have s := mul_pos (sq_pos_of_ne_zero na) q
  rw [id] at s
  exact (not_le.mpr s) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d))
    (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg u.le _)) (sq_nonneg _)))

theorem no_quartic (a b c d e l : ℝ) (na : a≠0) (p : 0<8*a*c-3*b^2)
    (q : 0<discriminant a b c d e) (root : a*l^4+b*l^3+c*l^2+d*l+e=0) : False := by
  let B := b+4*a*l
  let C := c+3*b*l+6*a*l^2
  let D := d+2*c*l+3*b*l^2+4*a*l^3
  let E := a*l^4+b*l^3+c*l^2+d*l+e
  have f : invariantI a B C D E = invariantI a b c d e := by
    unfold invariantI B C D E
    ring
  have g : invariantJ a B C D E = invariantJ a b c d e := by
    unfold invariantJ B C D E
    ring
  apply no_zero_root a B C D na
  · convert p using 1
    unfold B C
    ring
  · change E=0 at root
    rw [root] at f g
    rw [discriminant,f,g]
    exact q

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
