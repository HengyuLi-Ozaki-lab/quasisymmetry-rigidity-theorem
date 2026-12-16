import Mathlib.Tactic

/- The even coefficients in the equal-order case. u,v,p are constants,
   U,V,P are quadratic coefficients multiplied by c. -/
namespace QSRPaper
theorem rankFour {F : Type*} [Field F] [CharZero F] (u v p U V P : F)
    (h0 : 225*u - 630*v - 17*p - 15*P = 0)
    (h2 : 588930*u + 1007715*v + 70664*p - 529830*U + 1551645*V - 33375*P = 0)
    (h4 : 1161989*u + 3256354*v + 264703*p - 3751041*U + 18421734*V - 307683*P = 0)
    (h6 : 63396*u - 177039*v - 73806*p - 2279402*U + 12882293*V - 248943*P = 0) :
    4*(4*v-u) + 3*(4*V-U) = 0 := by
  apply mul_left_cancel₀ (show (28307145168916965 : F) ≠ 0 by norm_num)
  linear_combination (-780482735624053) * h0 + (266219437361) * h2 + (-87781717185) * h4 + (119831083425) * h6

theorem incompatible {F : Type*} [Field F] [CharZero F] (a c l u v U V : F)
    (ha : a ≠ 0) (h0 : 4*v-u = 6*a-c*l/3) (h2 : 4*V-U = 4*c*l/9)
    (h : 4*(4*v-u) + 3*(4*V-U) = 0) : False := by
  apply ha
  linear_combination (1/24)*h - (1/6)*h0 - (1/8)*h2
end QSRPaper
#print axioms QSRPaper.rankFour
#print axioms QSRPaper.incompatible
