import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

noncomputable def D (r : K) : Derivation ℂ K K := r • δ

structure Field (r t x z p U V T H : K) : Prop where
  dx : D r x = -(1+2*p+z)*x+t*U
  dz : D r z = -(x+z*(1+p+z))+t*V
  dp : D r p = -(1+p+z+x)*p+t*T
  obs : (2+z)*(p*x)+(1+z-p)*(p*z)=t*H

noncomputable def Xcoef (x z p : K) := 2+3*p+2*z+x
noncomputable def Zcoef (x z p : K) := 2+2*p+2*z+x
noncomputable def first (z : K) := 2+z
noncomputable def second (z p : K) := 1+z-p

noncomputable def left (r x z p : K) :=
  D r z-first z*Xcoef x z p-second z p
noncomputable def right (r x z p : K) :=
  D r z-D r p-second z p*Zcoef x z p

noncomputable def det (r x z p : K) :=
  first z*right r x z p-second z p*left r x z p
noncomputable def head (r t H h j z p : K) :=
  D r H + D r t/t*H-first z*h-second z p*j

noncomputable def coordM (r x z p H J : K) :=
  (right r x z p*H-second z p*J)/det r x z p
noncomputable def coordN (r x z p H J : K) :=
  (first z*J-left r x z p*H)/det r x z p

variable {r t x z p U V T H : K}

theorem deriv_num (r : K) : D r 1 = 0 ∧ D r 2 = 0 :=
  ⟨by simpa using derivative_numeral (D r) 1,by simpa using derivative_numeral (D r) 2⟩

theorem Field.products (h : Field r t x z p U V T H) :
    D r (p*x) = -Xcoef x z p*(p*x)+t*(T*x+p*U) ∧
    D r (p*z) = -(p*x)-Zcoef x z p*(p*z)+t*(T*z+p*V) := by
  rw [Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    h.dx,h.dz,h.dp]
  unfold Xcoef Zcoef
  constructor <;> ring

theorem Field.next (h : Field r t x z p U V T H) (nt : t ≠ 0) :
    left r x z p*(p*x)+right r x z p*(p*z) =
      t*head r t H (T*x+p*U) (T*z+p*V) z p := by
  have d := congrArg (D r) h.obs
  have aa := (deriv_num r).1
  have bb := (deriv_num r).2
  rw [map_add,Derivation.leibniz,h.products.1,Derivation.leibniz (D r) _ (p*z),h.products.2,
    Derivation.leibniz (D r) t H,map_add,map_sub,map_add,aa,bb] at d
  simp only [smul_eq_mul] at d
  unfold left right head first second
  rw [mul_sub t,mul_sub t,mul_add t,←mul_assoc t (D r t / t),mul_div_cancel₀ _ nt]
  linear_combination d

theorem Field.solve (h : Field r t x z p U V T H) (nt : t ≠ 0)
    (nd : det r x z p ≠ 0) :
    let J := head r t H (T*x+p*U) (T*z+p*V) z p
    p*x = t*coordM r x z p H J ∧ p*z = t*coordN r x z p H J := by
  intro J
  have f : first z*(p*x)+second z p*(p*z)=t*H := h.obs
  have g : left r x z p*(p*x)+right r x z p*(p*z)=t*J := h.next nt
  unfold coordM coordN
  constructor
  · rw [←mul_div_assoc,eq_div_iff nd,det]
    linear_combination right r x z p*f-second z p*g
  · rw [←mul_div_assoc,eq_div_iff nd,det]
    linear_combination first z*g-left r x z p*f

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

