import Law0aj

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

section
variable {x y p q : K}

theorem climb1 (eq : δ x= -x^2-q+(y-x)*p) (dq : δ q=0) :
    (δ (x))=(((((y)-(x))*(p)-(x)*(x))*((1:ℕ):K))+(-q)) := by
  rw [eq];push_cast;ring

theorem climb2 (eq : δ x= -x^2-q+(y-x)*p) (dq : δ q=0) :
    (δ (δ (x)))=(((((y)-(x))*(δ (p))-(x)*(δ (x)))*((1:ℕ):K))+((((δ (y))-(δ (x)))*(p)-(δ (x))*(x))*((1:ℕ):K))) := by
  conv_lhs => rw [climb1 eq dq]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    smul_eq_mul,dq]
  push_cast
  ring

theorem climb3 (eq : δ x= -x^2-q+(y-x)*p) (dq : δ q=0) :
    (δ (δ (δ (x))))=(((((y)-(x))*(δ (δ (p)))-(x)*(δ (δ (x))))*((1:ℕ):K))+((((δ (y))-(δ (x)))*(δ (p))-(δ (x))*(δ (x)))*((2:ℕ):K))+((((δ (δ (y)))-(δ (δ (x))))*(p)-(δ (δ (x)))*(x))*((1:ℕ):K))) := by
  conv_lhs => rw [climb2 eq dq]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    smul_eq_mul,dq]
  push_cast
  ring

theorem climb4 (eq : δ x= -x^2-q+(y-x)*p) (dq : δ q=0) :
    (δ (δ (δ (δ (x)))))=(((((y)-(x))*(δ (δ (δ (p))))-(x)*(δ (δ (δ (x)))))*((1:ℕ):K))+((((δ (y))-(δ (x)))*(δ (δ (p)))-(δ (x))*(δ (δ (x))))*((3:ℕ):K))+((((δ (δ (y)))-(δ (δ (x))))*(δ (p))-(δ (δ (x)))*(δ (x)))*((3:ℕ):K))+((((δ (δ (δ (y))))-(δ (δ (δ (x)))))*(p)-(δ (δ (δ (x))))*(x))*((1:ℕ):K))) := by
  conv_lhs => rw [climb3 eq dq]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    smul_eq_mul,dq]
  push_cast
  ring

theorem climb5 (eq : δ x= -x^2-q+(y-x)*p) (dq : δ q=0) :
    (δ (δ (δ (δ (δ (x))))))=(((((y)-(x))*(δ (δ (δ (δ (p)))))-(x)*(δ (δ (δ (δ (x))))))*((1:ℕ):K))+((((δ (y))-(δ (x)))*(δ (δ (δ (p))))-(δ (x))*(δ (δ (δ (x)))))*((4:ℕ):K))+((((δ (δ (y)))-(δ (δ (x))))*(δ (δ (p)))-(δ (δ (x)))*(δ (δ (x))))*((6:ℕ):K))+((((δ (δ (δ (y))))-(δ (δ (δ (x)))))*(δ (p))-(δ (δ (δ (x))))*(δ (x)))*((4:ℕ):K))+((((δ (δ (δ (δ (y)))))-(δ (δ (δ (δ (x))))))*(p)-(δ (δ (δ (δ (x)))))*(x))*((1:ℕ):K))) := by
  conv_lhs => rw [climb4 eq dq]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    smul_eq_mul,dq]
  push_cast
  ring

theorem climb6 (eq : δ x= -x^2-q+(y-x)*p) (dq : δ q=0) :
    (δ (δ (δ (δ (δ (δ (x)))))))=(((((y)-(x))*(δ (δ (δ (δ (δ (p))))))-(x)*(δ (δ (δ (δ (δ (x)))))))*((1:ℕ):K))+((((δ (y))-(δ (x)))*(δ (δ (δ (δ (p)))))-(δ (x))*(δ (δ (δ (δ (x))))))*((5:ℕ):K))+((((δ (δ (y)))-(δ (δ (x))))*(δ (δ (δ (p))))-(δ (δ (x)))*(δ (δ (δ (x)))))*((10:ℕ):K))+((((δ (δ (δ (y))))-(δ (δ (δ (x)))))*(δ (δ (p)))-(δ (δ (δ (x))))*(δ (δ (x))))*((10:ℕ):K))+((((δ (δ (δ (δ (y)))))-(δ (δ (δ (δ (x))))))*(δ (p))-(δ (δ (δ (δ (x)))))*(δ (x)))*((5:ℕ):K))+((((δ (δ (δ (δ (δ (y))))))-(δ (δ (δ (δ (δ (x)))))))*(p)-(δ (δ (δ (δ (δ (x))))))*(x))*((1:ℕ):K))) := by
  conv_lhs => rw [climb5 eq dq]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    smul_eq_mul,dq]
  push_cast
  ring

end
theorem gap0 (rot : Rotation h i) :
    δ (ShearGd.Z h i)= -(ShearGd.Z h i)^2-q68 h+(Z₂ h i-ShearGd.Z h i)*N h i := by
  rw [lawZ rot];ring

theorem split0 (rot : Rotation h i) : A h=i*((Z₂ h i-ShearGd.Z h i)/2) := by
  unfold Z₂
  linear_combination A h * rot.sq

theorem mean0 (h : Ready u m) (i : K) : W h=(ShearGd.Z h i+Z₂ h i)/2 := by
  unfold Z₂ ShearGd.Z
  ring

theorem dmean (h : Ready u m) (i : K) (j : ℕ) :
    δ^[j] (X h)=(δ^[j] (P h i)+δ^[j] (N h i)+δ^[j] (ShearGd.Z h i)+δ^[j] (Z₂ h i))/2 := by
  induction j with
  | zero => exact lawX h i
  | succ j hj =>
    simp only [Function.iterate_succ_apply',hj,div_eq_mul_inv,Derivation.leibniz,
      Derivation.leibniz_inv,smul_eq_mul,show δ 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast δ 2,map_add]
    ring

theorem dspin (rot : Rotation h i) (van : m.lam=0) (j : ℕ) :
    δ^[j] (torque h)=i*((δ^[j] (N h i)-δ^[j] (P h i)+δ^[j] (ShearGd.Z h i)-δ^[j] (Z₂ h i))/2) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have rel := lawN rot
    rw [Vt,van,map_zero,zero_div,sub_zero] at rel
    linear_combination rel-i*lawX h i
  | succ j hj =>
    simp only [Function.iterate_succ_apply',hj,div_eq_mul_inv,Derivation.leibniz,
      Derivation.leibniz_inv,smul_eq_mul,show δ 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast δ 2,map_add,map_sub,rot.di]
    ring

theorem dq0 (h : Ready u m) : δ (q68 h)=0 := by
  rw [q68,Derivation.leibniz,Derivation.map_algebraMap,Derivation.map_algebraMap,
    smul_eq_mul,smul_eq_mul,mul_zero,mul_zero,add_zero]

end QSR.Integration.Ord.AxisField.Lower.Four0ak
