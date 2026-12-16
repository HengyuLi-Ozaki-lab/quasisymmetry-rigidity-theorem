import ActualAD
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
namespace ConstAE
open FaceZ





open EqualAD Equal0v SmallAB

variable {F : Type} [Field F] [CharZero F] {z t w x d a b l p q r k0 k1 k2 k3 k4 k5 k6 : F}

noncomputable def r0 {F : Type} [Field F] (a b l p r : F) :=
  a^2*b^2*l+2*a^2*b*p-4*a^2*b-4*a*b^2*r
noncomputable def r1 {F : Type} [Field F] (a b q : F) := -6*a*b*q
noncomputable def r2 {F : Type} [Field F] (a b l p r : F) := a*b*l-4*a*p-4*a+2*b*r

def Rad {F : Type} [Field F] (a b l p q r z w x d : F) : Prop :=
  4*a*(z+4)*(d+3*w*x)+z*(r0 a b l p r + r1 a b q*w + r2 a b l p r*w^2)+
  4*a*(a*b-2*w^2)=0
def Hop {F : Type} [Field F] (c z w x d : F) : Prop :=
  (z-8)*d+(2-13*z)*w*x+9*z*x^2+2*c*(z-2)+6*(z-1)*w^2=0

theorem primary (nt : t≠0) (h : z*t^2=1)
    (eq : Leading a b l p q r k0 k1 k2 k3 k4 k5 k6 w x x t d d) :
    Rad a b l p q r z w x d ∧ Hop (a*b) z w x d := by
  obtain ⟨u,v,_⟩ := eq
  constructor
  · unfold FaceZ.radial corrR at u
    unfold Rad r0 r1 r2
    linear_combination z*u-(4*a^2*b + 16*a*d - 8*a*w^2 + 48*a*w*x)*h
  · unfold corrH at v
    unfold Hop
    apply mul_left_cancel₀ nt
    linear_combination z*v-t*(-4*a*b - 8*d - 6*w^2 + 2*w*x)*h

theorem singularQuad (h : -4*t^2=1)
    (eq : Leading a b l p q r (pol0 a) (pol1 a b q) (pol2 a b l p r) k3 k4 k5 k6 w x x t d d)
    (hp : 2*p-(b*l-3)=0) (hq : q=0) (hr : 2*b*r-a*(b*l-4)=0)
    (D : 2*d+6*x^2-9*w*x+2*a*b+5*w^2=0) :
    24*a^2*((12*x-17*w)^2-71*w^2+20*a*b)-16*(k3+k4*w+k5*w^2+k6*w^3)=0 := by
  have j := eq.2.2
  unfold SmallAB.residual pol0 pol1 pol2 corrJ at j
  linear_combination -16*j+
    (-4*(-48*a^3*b^2*l - 96*a^3*b*p - 96*a^3*b + 192*a^2*b^2*r - 84*a^2*b*l*w^2 + 144*a^2*b*l*w*x + 396*a^2*b*q*w - 432*a^2*b*q*x - 528*a^2*d + 336*a^2*p*w^2 - 576*a^2*p*w*x + 672*a^2*w^2 - 2160*a^2*w*x + 720*a^2*x^2 - 168*a*b*r*w^2 + 288*a*b*r*w*x)+(-4*t^2+1)*(-96*a^3*b - 384*a^2*d + 1104*a^2*w^2 - 3552*a^2*w*x + 2304*a^2*x^2))*h+
    864*a^2*D-1584*a^2*b*w*hq-96*a^2*(-2*a*b+7*w^2)*hp+48*a*(-8*a*b+7*w^2)*hr

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
