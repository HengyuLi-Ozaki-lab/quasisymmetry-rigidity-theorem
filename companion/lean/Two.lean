import Mathlib.Tactic

namespace QSRPaper

abbrev Row3 := ℤ × ℤ × ℤ

/-- At the two stationary values of t only multiplication by N remains. -/
def rowNext (t : ℤ) (p : Row3) : Row3 :=
  let (x,y,z) := p
  (-23*x+58*y+90*z,278*x-73*y-90*z,(19*t-78)*x+(18-14*t)*y+(-15-45*t)*z)

def observed (t : ℤ) : ℤ :=
  let p : Row3 := (13,-40,21-2*t)
  let q := rowNext t p
  let r := rowNext t q
  let (x,y,z) := p
  let (d,e,f) := q
  let (g,h,i) := r
  x*(e*i-f*h)-y*(d*i-f*g)+z*(d*h-e*g)

theorem smallRanks : observed (-1) % 7 = 4 ∧ observed 0 % 7 = 3 := by
  decide

/-- The product identity of Appendix I. The row polynomials R, J and
the three partial derivatives of J have been multiplied by c.
This polynomial calculation works even over a commutative ring. -/
theorem boundedObservation {R : Type*} [CommRing R] (a c l d n w t f : R) :
    let z := w^2
    let v := w*f
    let u := c*t+v
    let L := 2*(a-9*d-12*u+15*c*l)
    let B := 6*u^2+(4*d-2*a-9*c*l)*u-d*a+2*n*c+2*a*c*l
    let C := c*(2*u^2+(2*d-4*c*l)*u+n*c)
    let radial := c*(c*t^2+6*v*t-c*l*t+4*f^2-3*l*v+a*l)-a*d
    let J := c*((2*c-z)*t^2-8*v*t+(2*d-4*c*l)*t+n)+(12*c*l-7*d)*v
    let Jw := c*(-2*w*t^2-8*f*t)+(12*c*l-7*d)*f
    let Jt := c*(2*(2*c-z)*t-8*v+2*d-4*c*l)
    let Jf := -8*c*w*t+(12*c*l-7*d)*w
    w*(-(z+c)*Jw+f*Jt+v*Jf)+(2*z+c)*J+z*(c*a*(l-2*t)+radial) =
      (18*z-6*c)*v^2+z*L*v+z*B+C := by
  dsimp
  ring

section
variable {F : Type*} [Field F] [CharZero F]

/-- Once the rationality and pole bounds have been established, the
weighted difference of the forcing terms has a fixed even part. -/
theorem affineObservation (c w x₀ x₁ z : F) :
    let x := x₀+x₁*w
    let y := x+w*z/3
    let u := -(c+w^2)*x₁-(-23*w*x+278*w*y+(19*c-78*w^2)*z)/45
    let v := -(c+w^2)*(x₁+z/3)-(58*w*x-73*w*y+(18*w^2-14*c)*z)/45
    4*v-u = (x₁-z/9)*(4*w^2-3*c)+7*x₀*w := by
  dsimp
  ring

theorem oppositeRoots (c a l α γ w : F) (na : a ≠ 0) (root : 4*w^2=3*c)
    (pos : 6*a+l*(4*w^2-3*c)/9=α*(4*w^2-3*c)+γ*w)
    (neg : 6*a+l*(4*(-w)^2-3*c)/9=α*(4*(-w)^2-3*c)+γ*(-w)) : False := by
  apply na
  linear_combination pos/12 + neg/12 + (α/6-l/54)*root

/-- The scalar equation for the second residue leaves incompatible
coefficients already in degrees two and one. -/
theorem scalarConflict (a c α : F) (na : a ≠ 0) (nc : c ≠ 0)
    (hi : 4*α=16*a^2) (lo : c*α=6*c*a^2) : False := by
  apply (mul_ne_zero nc (pow_ne_zero 2 na))
  linear_combination (c/8)*hi - lo/2
end

end QSRPaper
#print axioms QSRPaper.smallRanks
#print axioms QSRPaper.affineObservation
#print axioms QSRPaper.oppositeRoots
#print axioms QSRPaper.scalarConflict
#print axioms QSRPaper.boundedObservation
