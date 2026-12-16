import Primitive1G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

section
variable {E : Type} [_root_.Field E]

noncomputable def rowL (a c l d U : E) := 2*(-9*d-12*U+a+15*c*l)
noncomputable def rowB (a c l d n U : E) := 4*d*U-d*a+2*n*c+6*U^2-2*U*a-9*U*c*l+2*a*c*l
noncomputable def rowC (c l d n U : E) := c*(2*d*U+n*c+2*U^2-4*U*c*l)
noncomputable def row0 (c z A B C F : E) := (18*z-6*c)*A+z*B+z*C+F

noncomputable def constraint (a c l d n w t f : E) :=
  let v := w*f
  let U := c*t+v
  row0 c (w^2) (v^2) (rowL a c l d U*v) (rowB a c l d n U) (rowC c l d n U)

theorem pullback (a c l d n w t f y : E) (ck : c≠0) :
    constraint a c l d n w t f =
      -w*(c*w*(-w*y-a*(l-2*t)-rad a c l d 0 w t f)+c*y*(-(w^2+c))-dJ c l d 0 w t f)
      -(2*w^2+c)*(c*w*y-pJ c l d 0 n w t f) := by
  unfold constraint row0 rowL rowB rowC dJ pJ
  have j := radicalIdentity a l d 0 w t f ck
  unfold pR at j
  linear_combination -(w^2)*j

noncomputable def cubic (p q r s z : E) := p+q*z+r*z^2+s*z^3

noncomputable def linF (c l d t : E) := -8*c*t+12*c*l-7*d
noncomputable def eConst (c g : E) := -c^2*g
noncomputable def eOne (c a t A g r H F : E) := c*(c*g+A*t^2+a^2-r)-H*F
noncomputable def eTwo (c t g j r H F : E) := c*(3*c*j+2*g+2*t^4-r)-H*F
noncomputable def eThree (c j : E) := 4*c*j

noncomputable def CErr (c d l w t A R H : E) :=
  c*A*(-t^2*w)+c*w*R-(-2*c*w*t^2*A+(-8*c*t+12*c*l-7*d)*w*H)

theorem combine (c a l d t w A g i j r s H I : E) :
    let z := w^2
    let G := c*(g+i*z+j*z^2)
    let P := -2*c*w*(z+c)*(i+2*j*z)
    let F := linF c l d t
    let R := 2*(-t^2*w)^2+a^2-(r+s*z)
    let Y := CErr c d l w t A R (H+I*z)
    (-w)*(P-2*w*G-Y)-(2*w^2+c)*G =
      cubic (eConst c g) (eOne c a t A i r H F)
        (eTwo c t i j s I F) (eThree c j) (w^2) := by
  unfold CErr linF cubic eConst eOne eTwo eThree
  ring
end

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
