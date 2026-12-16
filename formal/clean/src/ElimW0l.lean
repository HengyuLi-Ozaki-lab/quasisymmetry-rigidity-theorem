import FoundW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f


theorem eliminateW0l {F : Type} [Field F] [CharZero F] {x z C K₀ a : F}
    (nc : C≠0) (px : PosIW1i x) (eq : C^2= -4*a^2)
    (p : C*(x+1)*(-6*x*(x+2)*z - 2*(x+4)*((2-x)*z) + 4*(2*(2-x)*z)) -
          x*1*(x*K₀+8*a^2)=0)
    (h : -6*C*1*(x+1)*(x^2*K₀ - 10*x^2*a^2 - 24*x*a^2 - 16*a^2) +
      24*a^2*(x+1)*(3*x^2*(23*x+14)*z + x*(x+2)*((2-x)*z) -
         (11*x+4)*(2*(2-x)*z) - 2*(2*(2-x)*(2+x)*z))=0) :
    (8*x^2-2*x-4)*K₀+(5*x^2+100*x+56)*a^2=0 ∧
    4*(x+1)*(8*x^2-2*x-4)*C*z=(5*x^2+16*x+8)*a^2 := by
  have nx := nonzeroIW1i px
  have nn : x+1≠0 := by
    obtain ⟨v,pv,hv⟩ := px
    rw [hv]
    exact_mod_cast (show v+1≠0 by positivity)
  have a1 : 4*(x+1)*(x+4)*C*z + x*K₀ + 8*a^2=0 := by
    apply mul_left_cancel₀ nx
    linear_combination -p
  have a2 : x^2*K₀ - (10*x^2+24*x+16)*a^2 + 4*(x+1)*(17*x^2-8)*C*z=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-6:F)≠0) nc) nn)
    linear_combination h - 24*(x+1)^2*(17*x^2-8)*z*eq
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero nx)
    linear_combination (17*x^2-8)*a1 - (x+4)*a2
  · linear_combination (a2-x*a1)/2

end QSR.Integration.Ord.AxisField.Lower
