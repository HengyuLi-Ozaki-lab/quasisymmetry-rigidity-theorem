import Mathlib.Tactic

/- Independent, small algebraic steps in the pole argument.
   The extraction of the leading coefficients and the valuation estimates
   remain separate. All identities below are over characteristic zero. -/
namespace QSRPaper
variable {F : Type*} [Field F] [CharZero F]

/-- The strongest derivatives of the first row, its derivative and the
third row cannot satisfy either of the two possible rates. -/
theorem fastQuartic (e r i q : F)
    (ha : i + r^2 - 7*e*r + 5*e^2 = 0)
    (hb : q + 3*i*r - 9*e*i - 16*e*r^2 + 41*e^2*r - 20*e^3 = 0)
    (hc : 3*r*q + 3*i^2 + 11*e*q - 24*e*r*i - 24*e*r^3 - 75*e^2*i +
      40*e^2*r^2 + 292*e^3*r - 250*e^4 = 0)
    (rate : (e = 0 ∧ r = 1) ∨ (e = 1 ∧ i+r-2*r^2 = 0)) : False := by
  have hi : i = -r^2 + 7*e*r - 5*e^2 := by linear_combination ha
  have hq : q = -3*i*r + 9*e*i + 16*e*r^2 - 41*e^2*r + 20*e^3 := by
    linear_combination hb
  rw [hq, hi] at hc
  have g : 4*r^4-17*e*r^3+27*e^2*r^2+3*e^3*r-25*e^4 = 0 := by
    linear_combination (1/3)*hc
  rcases rate with ⟨rfl,rfl⟩|⟨rfl,h⟩
  · norm_num at g
  · have split : (3*r-5)*(r-1) = 0 := by linear_combination hi - h
    rcases mul_eq_zero.mp split with hr|hr
    · have he : r = 5/3 := by linear_combination (1/3)*hr
      rw [he] at g
      norm_num at g
    · rw [sub_eq_zero.mp hr] at g
      norm_num at g

/-- Regularity has already made x and y rational functions when this
specialization is taken. There is no assertion that an axis has w² = -c. -/
theorem regularTest (w x y : F) (hw : w ≠ 0)
    (hy : 13*y = 4*w)
    (hp : -3*w^2 + 2*w*(x+5*y) + 4*(-2*x*y+2*y^2) = 0)
    (hg : -7*w^2/2-w*(22*x-37*y)+4*(4*x^2-6*x*y+8*y^2)=0) : False := by
  have e : y = 4*w/13 := by linear_combination (1/13)*hy
  rw [e] at hp hg
  have ex : x = 47*w/26 := by
    apply mul_left_cancel₀ hw
    linear_combination (-13/6)*hp
  rw [ex] at hg
  apply pow_ne_zero 2 hw
  linear_combination (338/3407)*hg

omit [CharZero F] in
/-- One cancellation for the planar pair. No non-null assumption is needed. -/
theorem planarIdentity (x s d p f q z r m n : F) :
    (x^2+s^2)*(d*m+p*n+3*(f*z+q*r)) -
    (x*d+s*p)*(x*m+s*n+4*(d*z+p*r)+3*(f^2+q^2)) -
    (d*s-p*x)*(m*s-n*x+2*(z*p-r*d)) -
    3*(x*z+s*r+d*f+p*q)*(x*f+s*q+d^2+p^2) -
    3*(f*s-q*x)*(z*s-r*x+f*p-q*d) +
    6*(x*d+s*p)*(d*z+p*r+f^2+q^2) +
    (d^2+p^2)*(x*z+s*r+3*(d*f+p*q)) = 0 := by
  ring

omit [CharZero F] in
/-- The rotating contribution, already multiplied by twice x cubed. -/
theorem rotatingCoefficient (x s p : F) (hp : p ≠ 0) (hn : x^2+s^2 ≠ 0) :
    (x^2+s^2)*p^4*(-(29*x^2-63*s^2)+18*(x^2-2*s^2)+2*(6*x^2-13*s^2)) ≠ 0 := by
  have h : -(29*x^2-63*s^2)+18*(x^2-2*s^2)+2*(6*x^2-13*s^2) = x^2+s^2 := by ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp)) hn

/-- Compatibility of the linearized equation with its derivative forces
the scale direction to vanish. -/
theorem lineCompatibility (i p u r : F) (hi : i^2 = -1) (hp : p ≠ 0)
    (hr : r = -7*i*u*p^2/2) (hd : 16*r = -u*p*(27*i*p+26*i*p)) :
    u = 0 := by
  have ni : i ≠ 0 := by intro he; rw [he] at hi; norm_num at hi
  apply mul_left_cancel₀ (mul_ne_zero ni (pow_ne_zero 2 hp))
  linear_combination (16/3)*hr - (1/3)*hd

end QSRPaper
#print axioms QSRPaper.fastQuartic
#print axioms QSRPaper.regularTest
#print axioms QSRPaper.planarIdentity
#print axioms QSRPaper.rotatingCoefficient
#print axioms QSRPaper.lineCompatibility
