import Mathlib.Tactic

/- Small algebraic inferences in the null charts. The geometric input
   and the order estimates are kept separate from these field identities. -/
namespace QSRPaper
variable {F : Type*} [Field F] [CharZero F]

theorem commonDirection (y : F)
    (r : (2*y+1)*(16*y^2+263*y+88) = 0)
    (s : (2*y+1)*(16*y^2+49*y+24) = 0) : 2*y+1 = 0 := by
  by_contra hn
  have a := (mul_eq_zero.mp r).resolve_left hn
  have b := (mul_eq_zero.mp s).resolve_left hn
  have eq : y = -32/107 := by linear_combination a/214 - b/214
  rw [eq] at a
  norm_num at a

omit [CharZero F] in
/-- Differentiate the line that contains the tuple. The last three
    assumptions are the instances of this rule needed here. -/
theorem threeCurves (g p B V : F)
    (hB : B^5 = 0) (hP : (p*(g+p)*(g+2*p))^3 = 0)
    (l0 : p = 0 → p*(1-p)+V = 0)
    (l1 : g+p = 0 → g*(1+g-B)+(p*(1-p)+V) = 0)
    (l2 : g+2*p = 0 → g*(1+g-B)+2*(p*(1-p)+V) = 0)
    (two : (2 : F) ≠ 0) :
    B = 0 ∧ ((p = 0 ∧ V = 0) ∨ (g = -p ∧ V = 0) ∨
             (g = -2*p ∧ V = -p^2)) := by
  have hb : B = 0 := by
    by_contra hn
    exact pow_ne_zero 5 hn hB
  have e : p*(g+p)*(g+2*p) = 0 := by
    by_contra hn
    exact pow_ne_zero 3 hn hP
  subst B
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp e with e | e
  · rcases mul_eq_zero.mp e with e | e
    · exact Or.inl ⟨e, by simpa [e] using l0 e⟩
    · right; left
      constructor
      · linear_combination e
      · linear_combination l1 e - (1+g-p)*e
  · right; right
    constructor
    · linear_combination e
    · apply mul_left_cancel₀ two
      linear_combination l2 e - (1+g-2*p)*e

omit [CharZero F] in
/-- The pure cubic terms in the two observations disappear together. -/
theorem cancelCubic (g B s l w : F) :
    9*g*(-816*g^2*B^3 + 16*s*l*g^3*(-(32*g+41)*(B+s*l)+s*(g+1)*(26*g+41)*w)) -
    16*(-459*g^3*B^3 + 18*s*l*g^4*(g+1)*(-19*B+s*((16*g+19)*w-19*l))) =
      9*g*48*s*l*g^3*(2*g-1)*(B+s*l-s*(g+1)*w) := by ring

/-- Recover all exceptional directions from the three lexicographic
    remainders. Here g has been normalized to one. -/
theorem unitDirections (p x V : F)
    (e : 3*(V-x) = p*(38*p^2+33*p+1)*(2*x+p^2+p))
    (m : x*(2*x+p^2+p) = 0)
    (r : p^2*(p+1)*(2*p+1)*(2*x+p^2+p) = 0) :
    (V = x ∧ 2*x+p^2+p = 0) ∨
    (x = 0 ∧ ((p = 0 ∧ V = 0) ∨ (p = -1 ∧ V = 0) ∨
              (p = -1/2 ∧ V = -1/4))) := by
  by_cases hp : 2*x+p^2+p = 0
  · left
    rw [hp] at e
    exact ⟨by linear_combination e/3, hp⟩
  have hx := (mul_eq_zero.mp m).resolve_right hp
  have ht := (mul_eq_zero.mp r).resolve_right hp
  subst x
  right
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp ht with ha | hb
  · rcases mul_eq_zero.mp ha with ha | ha
    · have h : p = 0 := by
        by_contra hn
        exact pow_ne_zero 2 hn ha
      exact Or.inl ⟨h, by rw [h] at e; linear_combination e/3⟩
    · have h : p = -1 := by linear_combination ha
      exact Or.inr (Or.inl ⟨h, by rw [h] at e; linear_combination e/3⟩)
  · have h : p = -1/2 := by linear_combination hb/2
    exact Or.inr (Or.inr ⟨h, by rw [h] at e; linear_combination e/3⟩)

omit [CharZero F] in
/-- The polynomial defining the reference edge has a derivative
    divisible by that same polynomial. -/
theorem edgeInvariant (p x : F) :
    2*(2*(1-p)*x) + 2*(p-x)*(p*(1-p)+x*(1-p)-2*(1-p)*x) =
      2*(1-p)*(2*x+(p-x)^2) := by ring

/-- The two exceptional leading coefficients for the x-direction
    have independent rows. -/
theorem exteriorIndependent (u v : F)
    (h : -656*u/9 - 272*v/27 = 0)
    (k : 38*u/9 + 17*v/27 = 0) : u = 0 ∧ v = 0 := by
  constructor
  · linear_combination (-3/16)*h - 3*k
  · linear_combination (171/136)*h + (369/17)*k

/-- Eliminate the coefficient of the first row before using the
    indicial determinant for the slow pole. -/
theorem slowIndicial (q b u v : F)
    (n1 : q ≠ 1) (n2 : q ≠ 2) (n3 : q ≠ 3)
    (r : 2*(q-3)*u+b*v = 0)
    (s : -(q-2)*(q-1)^2*v/2 = 0) : u = 0 ∧ v = 0 := by
  have h2 := sub_ne_zero.mpr n2
  have h3 := sub_ne_zero.mpr n3
  have h1 := sub_ne_zero.mpr n1
  have hv : v = 0 := by
    by_contra hn
    exact div_ne_zero (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 h1)) hn) (by norm_num) s
  rw [hv, mul_zero, add_zero] at r
  exact ⟨(mul_eq_zero.mp r).resolve_left (mul_ne_zero (by norm_num) h3),hv⟩

end QSRPaper
#print axioms QSRPaper.commonDirection
#print axioms QSRPaper.threeCurves
#print axioms QSRPaper.cancelCubic
#print axioms QSRPaper.unitDirections
#print axioms QSRPaper.edgeInvariant
#print axioms QSRPaper.exteriorIndependent
#print axioms QSRPaper.slowIndicial
