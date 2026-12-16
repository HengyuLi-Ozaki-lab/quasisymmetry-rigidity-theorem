import Stop1D
import Balance1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {a c l D F N : ℂ} {t : ResidueField O}

theorem splitRoot (co : ConstantsIn O) (a c l D : ℂ) (nc : c≠0)
    (e : putConstant co a*putConstant co D=
      putConstant co c*(2*putConstant co c*t^2-putConstant co c*t*putConstant co l-
          2*putConstant co a*t+2*putConstant co a*putConstant co l)) :
    ∃ T : ℂ, t=putConstant co T := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := putConstant co
  let b := c^2*l+2*a*c
  obtain ⟨r,root⟩ := IsAlgClosed.exists_pow_nat_eq
    (b^2-8*c^2*(2*a*c*l-a*D)) (n:=2) (by decide)
  have h : (4*p c^2*t-p b)^2=p r^2 := by
    rw [←map_pow p r 2,root]
    unfold b p
    simp only [map_add,map_ofNat,map_sub,map_pow,map_mul]
    linear_combination -8*(putConstant co c)^2*e
  have d : 4*p c^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ((map_ne_zero _).mpr nc))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · refine ⟨(b+r)/(4*c^2),?_⟩
    rw [map_div₀,map_mul,map_ofNat,map_pow,map_add]
    apply (eq_div_iff d).mpr
    unfold p at *
    linear_combination e
  · refine ⟨(b-r)/(4*c^2),?_⟩
    rw [map_div₀,map_mul,map_ofNat,map_pow,map_sub]
    apply (eq_div_iff d).mpr
    unfold p at *
    linear_combination e

structure Profile (m : Mark Ω B Ψ) (r : Remaining) (T : ℂ) : Prop extends Solo m r where
  force0 : force m r=0
  balance : (m.a:ℂ)*moment m r=cst m*(2*cst m*T^2-cst m*T*m.lam-2*(m.a:ℂ)*T+2*(m.a:ℂ)*m.lam)
  adj0 : 2*moment m r*T+offset m r+2*cst m*T^2-4*cst m*T*m.lam=0

def Matched (h : Ready u m) (O : ValuationSubring K) (r : Remaining) (T : ℂ) : Prop :=
  Profile m r T ∧ Reduces O (torque h-algebraMap ℂ K T) 0 ∧
  Reduces O (δ (torque h)) 0 ∧
  Reduces O (correction h+(algebraMap ℂ K T)^2*W h) 0

theorem specialize (r : Remaining) (s : Solo m r) (co : ConstantsIn O) {w f y : ResidueField O}
    (rw : Reduces O (W h) w) (rt : Reduces O (torque h) t)
    (rf : Reduces O (δ (torque h)) f) (ry : Reduces O (correction h) y)
    (eF : putConstant co (force m r) = 0) (ef : f=0)
    (eb : putConstant co (m.a:ℂ)*putConstant co (moment m r)=
      putConstant co (cst m)*(2*putConstant co (cst m)*t^2-putConstant co (cst m)*t*putConstant co (m.lam:ℂ)-
          2*putConstant co (m.a:ℂ)*t+2*putConstant co (m.a:ℂ)*putConstant co (m.lam:ℂ)))
    (ez : 2*putConstant co (moment m r)*t+putConstant co (offset m r)+
       2*putConstant co (cst m)*t^2-4*putConstant co (cst m)*t*putConstant co (m.lam:ℂ)=0)
    (ey : y= -(t^2)*w) : ∃ T : ℂ, Matched h O r T := by
  obtain ⟨T,eq⟩ := splitRoot co _ _ _ _ (nc m) eb
  rw [eq] at eb ez ey rt
  refine ⟨T,⟨s,(map_eq_zero_iff _ (putConstant co).injective).mp eF,?_,?_⟩,?_,ef ▸ rf,?_⟩
  · apply (putConstant co).injective
    simp only [map_add,map_ofNat,map_mul,map_pow,map_sub]
    exact eb
  · apply (putConstant co).injective
    simp only [map_add,map_ofNat,map_mul,map_pow,map_zero,map_sub]
    exact ez
  · simpa only [sub_self] using rt.sub (co.specialize T)
  · simpa only [ey,neg_mul,neg_add_cancel] using ry.add (((co.specialize T).pow 2).mul rw)

end QSR.Integration.Ord.AxisField.Lower.Bounded1
