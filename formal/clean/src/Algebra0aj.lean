import Rational0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
set_option maxHeartbeats 230000000
set_option maxRecDepth 160000
variable {F : Type} [Field F] [CharZero F] {β : ℚ}
variable {a b l p q r α ι C : F}

noncomputable def headA (t v : F) := 2*t^2-10*t+v+10
noncomputable def headB (t v : F) := 4*t^3+2*t^2*v-40*t^2-13*t*v+130*t-v^2+26*v-144
noncomputable def lineA (v a d z : F) :=
  4*(v-1)*(v+2)*(2*v-1)*z-4*v*d+2*(v+3)*(2*v-1)*a
noncomputable def lineB (v a d z : F) :=
  48*(v-1)*(2*v^3-2*v^2+v-2)*z-32*(v-1)*(2*v-1)*d+16*(v-1)*(3*v^2+7*v-4)*a
noncomputable def lineC (v a d z : F) :=
  -288*(v-2)*(v-1)*(5*v^2-5*v+3)*z+144*(v-2)*(3*v-1)*d-48*(v-2)*(13*v^2+4*v-5)*a

theorem separate (hi : β<1) : ((β:F)-1)≠0 ∧ ((β:F)-2)≠0 := by
  constructor
  · intro d
    have eq : β-1=0 := by exact_mod_cast d
    linarith
  intro d
  have eq : β-2=0 := by exact_mod_cast d
  linarith

theorem high_test (lo : 0<β) (hi : β<1) (na : a≠0) (ni : ι≠0)
    (x : 4*ι*((β:F)-1)*headA (α+β) β=0)
    (y : 16*a*((β:F)-1)*headB (α+β) β=0) : False := by
  have nv := (separate (F:=F) hi).1
  exact no_high lo hi (α+β)
    ((mul_eq_zero.mp x).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) ni) nv))
    ((mul_eq_zero.mp y).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) na) nv))

theorem low_two (lo : 0<β) (hi : β<1) (na : a≠0) (ni : ι≠0)
    (x : ι*((β:F)-1)*(C*(8*(β:F)^2-4*β-8)-(l^2+6*ι*q))=0)
    (y : 16*a*((β:F)-2)*((β:F)-1)*(C*(6*(β:F)^2-10*β+6)-(l^2+6*ι*q))=0) :
    l^2+6*ι*q=0 := by
  obtain ⟨nv,nw⟩ := separate (F:=F) hi
  have xx := (mul_eq_zero.mp x).resolve_left (mul_ne_zero ni nv)
  have yy := (mul_eq_zero.mp y).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) nw) nv)
  have eq : 2*((β:F)^2+3*β-7)*C=0 := by
    linear_combination xx-yy
  have z := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) (minor_two lo hi))
  rw [z,zero_mul,zero_sub,neg_eq_zero] at xx
  exact xx

theorem mixed (v a d z : F)
    (x : lineA v a d z=0) (y : lineB v a d z=0) (w : lineC v a d z=0) :
    (-1536*a)*((v-2)*(v-1)^2*(v+1)*(2*v-1)*(4*v^3-42*v^2+93*v-46))=0 := by
  unfold lineA at x
  unfold lineB at y
  unfold lineC at w
  linear_combination
    -2304*(v-2)*(v-1)*(22*v^4-76*v^3+89*v^2-35*v+6)*x
    +576*(v-2)*(v-1)^2*(4*v^2-13*v+2)*y
    -64*(v-1)*(2*v^4+6*v^3-25*v^2+24*v-4)*w

theorem low_three (lo : 0<β) (hi : β<1) (na : a≠0)
    (x : lineA (β:F) a (2*a*p-b*r) (ι*C)=0)
    (y : a*lineB (β:F) a (2*a*p-b*r) (ι*C)=0)
    (w : a*lineC (β:F) a (2*a*p-b*r) (ι*C)=0) :
    β=1/2 ∧ 2*a*p-b*r=0 ∧ 21*(ι*C)=a := by
  have yy := (mul_eq_zero.mp y).resolve_left na
  have ww := (mul_eq_zero.mp w).resolve_left na
  have hb := delta_three lo hi ((mul_eq_zero.mp (mixed _ _ _ _ x yy ww)).resolve_left
    (mul_ne_zero (by norm_num) na))
  rw [hb,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at x yy
  unfold lineA at x
  unfold lineB at yy
  refine ⟨hb,?_,?_⟩
  · linear_combination -1/2*x
  · linear_combination 1/2*yy

end QSR.Integration.Ord.AxisField.Lower.Double0aj
