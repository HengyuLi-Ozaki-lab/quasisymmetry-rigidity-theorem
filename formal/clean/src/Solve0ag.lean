import Static0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Cone0ag
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 500000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem alternatives {F : Type} [Field F] [CharZero F] (a f y : F) (na : a≠0)
    (kR : (((((y^2)+(a^2))*((((f^2)-((2*f)*y))+(y^2))+(a^2)))*((((16*(f^2))-((12*f)*y))+(y^2))+(a^2)))/a)=0)
    (kH : (((((-(y^2))-(a^2))*((((f^2)-((2*f)*y))+(y^2))+(a^2)))*(((((((54*(f^2))*(y^2))-((514*(f^2))*(a^2)))-((54*f)*(y^3)))-(((114*f)*y)*(a^2)))+((5*(y^2))*(a^2)))+(5*(a^4))))/a)=0)
    (kG : (((((-(y^2))-(a^2))*((((f^2)-((2*f)*y))+(y^2))+(a^2)))*((((((((((((((((3680*(f^5))*y)-((8838*(f^4))*(y^2)))+((9418*(f^4))*(a^2)))+((7428*(f^3))*(y^3)))-(((7732*(f^3))*y)*(a^2)))-((2535*(f^2))*(y^4)))-(((1020*(f^2))*(y^2))*(a^2)))-((397*(f^2))*(a^4)))+((268*f)*(y^5)))+(((1390*f)*(y^3))*(a^2)))-(((558*f)*y)*(a^4)))-(3*(y^6)))-((109*(y^4))*(a^2)))-((69*(y^2))*(a^4)))+(37*(a^6))))/(a^2))=0) :
    y^2+a^2=0 ∨ (y-f)^2+a^2=0 := by
  by_contra fail
  obtain ⟨nl,nr⟩ := not_or.mp fail
  have n : (((y^2)+(a^2))*((((f^2)-((2*f)*y))+(y^2))+(a^2)))≠0 := by
    apply mul_ne_zero nl
    convert nr using 1
    ring
  have eR : ((((16*(f^2))-((12*f)*y))+(y^2))+(a^2))=0 := by
    apply mul_left_cancel₀ n
    rw [mul_zero]
    linear_combination (div_eq_zero_iff.mp kR |>.resolve_right na)
  have eH : ((((((((-54)*(f^2))*(y^2))+((514*(f^2))*(a^2)))+((54*f)*(y^3)))+(((114*f)*y)*(a^2)))-((5*(y^2))*(a^2)))-(5*(a^4)))=0 := by
    apply mul_left_cancel₀ n
    rw [mul_zero]
    linear_combination (div_eq_zero_iff.mp kH |>.resolve_right na)
  have eG : (((((((((((((((((-3680)*(f^5))*y)+((8838*(f^4))*(y^2)))-((9418*(f^4))*(a^2)))-((7428*(f^3))*(y^3)))+(((7732*(f^3))*y)*(a^2)))+((2535*(f^2))*(y^4)))+(((1020*(f^2))*(y^2))*(a^2)))+((397*(f^2))*(a^4)))-((268*f)*(y^5)))-(((1390*f)*(y^3))*(a^2)))+(((558*f)*y)*(a^4)))+(3*(y^6)))+((109*(y^4))*(a^2)))+((69*(y^2))*(a^4)))-(37*(a^6)))=0 := by
    apply mul_left_cancel₀ n
    rw [mul_zero]
    linear_combination (div_eq_zero_iff.mp kG |>.resolve_right (pow_ne_zero 2 na))
  have zero : 829440*f^6=0 := by
    linear_combination (((321557*(f^2))-((258738*f)*y))+(30276*(y^2)))*eH+7569*eG+(((((((((51840*(f^4))+((1779750*(f^3))*y))-((1764099*(f^2))*(y^2)))-((5877956*(f^2))*(a^2)))+((121104*f)*(y^3)))-(((2156556*f)*y)*(a^2)))-(22707*(y^4)))-((650934*(y^2))*(a^2)))+(280053*(a^4)))*eR
  have nf := (mul_eq_zero.mp zero).resolve_left (by norm_num)
  have eq : f=0 := by by_contra ne;exact pow_ne_zero 6 ne nf
  subst f
  apply nl
  linear_combination eR

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
