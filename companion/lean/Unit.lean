import Mathlib.Tactic

namespace QSRPaper

section Operators
variable {A U : Type*} [CommRing A] [AddCommGroup U] [Module A U]

/-- Compatibility of three rows for two columns. A can be a ring of
polynomials in a derivation acting on a graded piece of a valuation. -/
theorem compatibility (a b c d f g : A) (x y p q r : U)
    (h₀ : a • x + b • y = p) (h₁ : c • x + d • y = q)
    (h₂ : f • x + g • y = r) :
    (c*g-d*f) • p + (b*f-a*g) • q + (a*d-b*c) • r = 0 := by
  rw [← h₀, ← h₁, ← h₂]
  module

/-- A Bezout combination of the three minors gives injectivity over
any module. In particular no division by a differential operator occurs. -/
theorem recoverTwo (a b c d f g s t u : A) (x y : U)
    (bez : s*(a*d-b*c)+t*(c*g-d*f)+u*(f*b-g*a) = 1)
    (h₀ : a • x + b • y = 0) (h₁ : c • x + d • y = 0)
    (h₂ : f • x + g • y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · calc
      x = (s*(a*d-b*c)+t*(c*g-d*f)+u*(f*b-g*a)) • x := by rw [bez, one_smul]
      _ = (s*d-u*g) • (a • x + b • y) + (t*g-s*b) • (c • x + d • y)
          + (u*b-t*d) • (f • x + g • y) := by module
      _ = 0 := by simp [h₀,h₁,h₂]
  · calc
      y = (s*(a*d-b*c)+t*(c*g-d*f)+u*(f*b-g*a)) • y := by rw [bez, one_smul]
      _ = (u*f-s*c) • (a • x + b • y) + (s*a-t*f) • (c • x + d • y)
          + (t*c-u*a) • (f • x + g • y) := by module
      _ = 0 := by simp [h₀,h₁,h₂]

end Operators

variable {F : Type*} [Field F] [CharZero F]

/-- Constant non-null position after separability forces zero derivative. -/
theorem fixedPosition (d s : F) (h : d-3*d^2=0)
    (h₁ : 16*d^4-2*d^3+16*d^2*s^2-7*d*s^2+11*d+2*s^2-2=0) :
    (d=0 ∧ s^2=1) ∨ (d=1/3 ∧ s^2=-(145: F)/117) := by
  have hh : d*(1-3*d)=0 := by linear_combination h
  rcases mul_eq_zero.mp hh with h0|h3
  · left
    refine ⟨h0, ?_⟩
    rw [h0] at h₁
    linear_combination h₁/2
  · right
    have hd : d=1/3 := by linear_combination -h3/3
    refine ⟨hd, ?_⟩
    rw [hd] at h₁
    linear_combination 81*h₁/117

/-- Two terms of rate -1 and one of rate zero in the last projection. -/
theorem twoRates {V : Type*} [AddCommGroup V] (δ : V →+ V)
    (x y z : V) (h : x+y+z=0) (hx : δ x = -x)
    (hy : δ y = -y) (hz : δ z = 0) : z=0 ∧ x+y=0 := by
  have he := congrArg δ h
  rw [map_add,map_add,hx,hy,hz,map_zero] at he
  constructor
  · linear_combination (norm := abel) h + he
  · linear_combination (norm := abel) -he

end QSRPaper
#print axioms QSRPaper.compatibility
#print axioms QSRPaper.recoverTwo
#print axioms QSRPaper.fixedPosition
#print axioms QSRPaper.twoRates
