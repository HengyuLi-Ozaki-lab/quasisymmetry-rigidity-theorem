import Bound0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 120000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

variable {E : Type} [Field E] [CharZero E]

noncomputable def half (a l K ξ w v : E) : E :=
  -(K*a+2*a*l*ξ-8*a*l-4*a*v*ξ+10*a*v-4*l*v*w^2+4*v^2*w^2+w^4)/(2*w^2)

noncomputable def full (a l K ξ w s : E) : E :=
  (-2*K*a+(4-ξ)*s+6*a*l+l^2*w^2)/(8*w^2)

def residual (a b l K p r w x v s d ξ j : E) :=
  (2*x-3*w)*j +
    (-body a b l K p 0 r w x 0 0 v 0 0/(2*a)-d*(a*(l-2*v)-s)-(6*d-4-ξ)*s/2)


theorem clear {a b l K p r w x v s d ξ j : E} (na : a≠0)
    (row : residual a b l K p r w x v s d ξ j=0) :
    2*a*((2*x-3*w)*j-d*(a*(l-2*v)-s))-body a b l K p 0 r w x 0 0 v 0 0-
      (6*d-4-ξ)*s*a=0 := by
  unfold residual at row
  have e := div_mul_cancel₀ (-body a b l K p 0 r w x 0 0 v 0 0) (mul_ne_zero two_ne_zero na)
  linear_combination 2*a*row - e

theorem solve_half {a b l K p r w x v s ξ j : E}
    (na : a≠0) (nw : w≠0) (sq : w^2= -(a*b))
    (ed : p-b*r/a=1) (ex : 2*x=w) (es : (x-w)*s+a*w*(l-2*v)=0)
    (tag : ξ=4*p-2*b*r/a-b*l)
    (row : residual a b l K p r w x v s 1 ξ j=0) :
    s=2*a*(l-2*v) ∧ -w*j/(2*x)^2=half a l K ξ w v := by

  have hs : s=2*a*(l-2*v) := by
    apply mul_left_cancel₀ nw
    linear_combination -2*es+s*ex
  refine ⟨hs,?_⟩
  have hr : b*r=a*(p-1) := by
    field_simp at ed
    linear_combination -ed
  have hp : 2*p=ξ-2+b*l := by
    rw [show 2*b*r/a=2*(b*r/a) by ring] at tag
    linear_combination -tag-2*ed
  have hx : x=w/2 := by linear_combination ex/2
  have z := clear na row
  rw [hs,hx] at z
  unfold body at z
  have eq : 2*w*j=K*a+2*a*l*ξ-8*a*l-4*a*v*ξ+10*a*v-4*l*v*w^2+4*v^2*w^2+w^4 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero na)
    linear_combination -z+4*a*(-l+2*v)*hr-2*a^2*(-l+2*v)*hp-a*(16*a*b-4*l*v+4*v^2+21*w^2)*sq
  unfold half
  rw [ex,←eq]
  field_simp
  ring

theorem solve_full {a b l K p r w x v s ξ j : E}
    (na : a≠0) (nw : w≠0) (sq : w^2= -(a*b))
    (_ed : p-b*r/a=2) (ex : x=w) (es : (x-w)*s+a*w*(l-2*v)=0)
    (_tag : ξ=4*p-2*b*r/a-b*l)
    (row : residual a b l K p r w x v s 2 ξ j=0) :
    2*v=l ∧ -w*j/(2*x)^2=full a l K ξ w s := by

  have hv : 2*v=l := by
    apply mul_left_cancel₀ (mul_ne_zero na nw)
    linear_combination -es+s*ex
  refine ⟨hv,?_⟩
  have ht : v=l/2 := by linear_combination hv/2
  have z := clear na row
  rw [ht,ex] at z
  unfold body at z
  have eq : -2*w*j= -2*K*a+(4-ξ)*s+6*a*l+l^2*w^2 := by
    apply mul_left_cancel₀ na
    linear_combination z+a*(16*a*b-l^2+16*w^2)*sq
  unfold full
  rw [ex,←eq]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.Bound0y
