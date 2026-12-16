import Regular0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}



theorem scaledLaw {F : Type} [Field F] {x k p w a t l g : F} (_nk : k≠0) (hx : x=g/k) :
    k⁻¹*((2*x-2*w)*p+(2*w*a*(l-2*t)-4*x*a^2*k⁻¹^2))+
      p*(-(k⁻¹^2)*g) = (x-2*w)*(p/k)+(2*w*a*(l*k⁻¹-2*(t/k))-4*x*a^2*k⁻¹^3) := by
  subst x
  simp only [div_eq_mul_inv]
  ring

theorem unscaledLaw {F : Type} [Field F] {x k w a t l c : F} (nk : k≠0) :
    k^2*(0+2*w*(a*l/k^2-a^2/k^4-2*(a*t/k^2)-c-w^2))+
      (c+w^2)*(2*x*k^2)+(a^2*(-((k^2)⁻¹^2)*(2*x*k^2))+(k^2)⁻¹*0) =
    (2*x-2*w)*(k^2*(c+w^2)+a^2/k^2)+(2*w*a*(l-2*t)-4*x*a^2*k⁻¹^2) := by
  have eq : k^2*k⁻¹^2=1 := by rw [←mul_pow,mul_inv_cancel₀ nk,one_pow]
  simp only [div_eq_mul_inv,inv_pow]
  linear_combination (2*w*a*(l-2*t)-2*a^2*(w+x)*k⁻¹^2)*eq

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
