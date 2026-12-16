import SpecAD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}


open Equal0v SmallAB

def Leading {F : Type} [Field F] (a b l p q r k0 k1 k2 k3 k4 k5 k6 w x y t d e : F) : Prop :=
  radial a b l p q r x d w + corrR a b w x t (t*y) (t*(e+y^2))=0 ∧
  corrH a b w x d t (t*y) (t*(e+y^2))=0 ∧
  residual k0 k1 k2 k3 k4 k5 k6 x w + corrJ a b l p q r w x d t (t*y) (t*(e+y^2))=0

noncomputable def remP {F : Type} [Field F] (a b l p q r w : F) := a^2*b^2*l + 2*a^2*b*p - 4*a^2*b - 4*a*b^2*r + a*b*l*w^2 - 6*a*b*q*w - 4*a*p*w^2 - 4*a*w^2 + 2*b*r*w^2
noncomputable def remQ {F : Type} [Field F] (a b l p q r k0 k1 k2 k3 k4 k5 z w x y d e : F) :=
  -48*a^3*b^2*l - 96*a^3*b*p - 96*a^3*b + 192*a^2*b^2*r - 84*a^2*b*l*w^2 + 144*a^2*b*l*w*y + 396*a^2*b*q*w - 432*a^2*b*q*y - 576*a^2*d + 48*a^2*e + 336*a^2*p*w^2 - 576*a^2*p*w*y + 672*a^2*w^2 - 1824*a^2*w*x - 336*a^2*w*y + 192*a^2*x^2 + 480*a^2*x*y + 48*a^2*y^2 - 168*a*b*r*w^2 + 288*a*b*r*w*y + k0*x^2*z + k1*x*z + k2*w*x*z + k3*z + k4*w*z + k5*w^2*z

variable [CharZero F] {a b l p q r k0 k1 k2 k3 k4 k5 k6 w x y t d e z : F}

theorem leadingSplit (na : a≠0) (nt : t≠0) (rel : z*t^2=1)
    (init : Leading a b l p q r k0 k1 k2 k3 k4 k5 k6 w x y t d e) :
    z*(d+3*w*x+remP a b l p q r w*(4*a)⁻¹)+a*b-2*w^2+2*w*x+(10*w-8*x)*y+4*e+8*y^2=0 ∧
    z*(2*d-e+2*(a*b)+6*w^2-12*w*x+8*x^2-w*y+2*x*y-y^2)+
      (-4*(a*b)-6*w^2-4*w*x+(6*w+16*x)*y-8*e-16*y^2)=0 ∧
    8*d+2*(a*b)-64*y^2+30*w*y+48*x*y-23*w^2+44*w*x-32*x^2+
    z*(remQ a b l p q r k0 k1 k2 k3 k4 k5 z w x y d e*(-48*a^2)⁻¹)+z^2*w^3*(k6*(-48*a^2)⁻¹)=0 := by
  obtain ⟨I,H,J⟩ := init
  refine ⟨?_,?_,?_⟩
  · have n := mul_ne_zero (show (4:F)≠0 by norm_num) na
    have h := mul_inv_cancel₀ n
    apply mul_left_cancel₀ n
    unfold FaceZ.radial corrR at I
    unfold remP
    linear_combination z*I-(4*a^2*b + 16*a*e - 8*a*w^2 + 8*a*w*x + 40*a*w*y - 32*a*x*y + 32*a*y^2)*rel+
      z*(a^2*b^2*l + 2*a^2*b*p - 4*a^2*b - 4*a*b^2*r + a*b*l*w^2 - 6*a*b*q*w - 4*a*p*w^2 - 4*a*w^2 + 2*b*r*w^2)*h
  · apply mul_left_cancel₀ nt
    unfold corrH at H
    linear_combination z*H-t*(-4*a*b - 8*e - 6*w^2 - 4*w*x + 6*w*y + 16*x*y - 16*y^2)*rel
  · have n := mul_ne_zero (show (-48:F)≠0 by norm_num) (pow_ne_zero 2 na)
    have h := mul_inv_cancel₀ n
    apply mul_left_cancel₀ n
    unfold SmallAB.residual corrJ at J
    unfold remQ
    linear_combination z^2*J -
      (z*(-48*a^3*b^2*l - 96*a^3*b*p - 96*a^3*b + 192*a^2*b^2*r - 84*a^2*b*l*w^2 + 144*a^2*b*l*w*y + 396*a^2*b*q*w - 432*a^2*b*q*y - 576*a^2*d + 48*a^2*e + 336*a^2*p*w^2 - 576*a^2*p*w*y + 672*a^2*w^2 - 1824*a^2*w*x - 336*a^2*w*y + 192*a^2*x^2 + 480*a^2*x*y + 48*a^2*y^2 - 168*a*b*r*w^2 + 288*a*b*r*w*y) + (z*t^2+1)*(-96*a^3*b - 384*a^2*d + 1104*a^2*w^2 - 2112*a^2*w*x - 1440*a^2*w*y + 1536*a^2*x^2 - 2304*a^2*x*y + 3072*a^2*y^2))*rel+
      (z*(-48*a^3*b^2*l - 96*a^3*b*p - 96*a^3*b + 192*a^2*b^2*r - 84*a^2*b*l*w^2 + 144*a^2*b*l*w*y + 396*a^2*b*q*w - 432*a^2*b*q*y - 576*a^2*d + 48*a^2*e + 336*a^2*p*w^2 - 576*a^2*p*w*y + 672*a^2*w^2 - 1824*a^2*w*x - 336*a^2*w*y + 192*a^2*x^2 + 480*a^2*x*y + 48*a^2*y^2 - 168*a*b*r*w^2 + 288*a*b*r*w*y + k0*x^2*z + k1*x*z + k2*w*x*z + k3*z + k4*w*z + k5*w^2*z)+z^2*w^3*k6)*h

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
